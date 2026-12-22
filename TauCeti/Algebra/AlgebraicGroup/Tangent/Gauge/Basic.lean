/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.RingTheory.Derivation.Convolution
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic derivatives of points and the gauge action

Let $`H` be a commutative Hopf algebra over $`R`, the coordinate ring of an affine group $`G`, and
let $`D` be an $`R`-derivation of a commutative $`R`-algebra $`B`. A point $`g \in G(B)`, an algebra
map $`H \to B`, can be differentiated along $`D`: the composite $`D \circ g` is a derivation of $`H`
at the point $`g`. Translating it back to the identity by the convolution inverse gives the *right
logarithmic derivative*

$`\operatorname{dlog}(g) = (D \circ g) \star g^{-1}`,

a derivation of $`H` at the counit, that is, a tangent vector in $`\operatorname{Lie}(G)(B)`
({forward}`Derivation.pointRightLogDeriv`). For $`G = \operatorname{GL}_n` this is the matrix
$`(Dg) g^{-1}`
({name (scope := "TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge")}`TauCeti.GeneralLinear.tangentMatrix_pointRightLogDeriv`),
and for $`G = \mathbb{G}_m` it is $`Du / u`
({name (scope := "TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Gauge")}`TauCeti.MultiplicativeGroup.tangentLinearEquiv_pointRightLogDeriv`).

The logarithmic derivative is a crossed homomorphism for the adjoint action,
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g, \operatorname{dlog}(h))`,
and it vanishes exactly on the horizontal points, those with $`D \circ g = 0`. Twisting the adjoint
action by it gives the *gauge action*

$`\operatorname{gauge}(g, A) = \operatorname{Ad}(g, A) - \operatorname{dlog}(g)`

of $`G(B)` on tangent vectors $`A`, which read as the connections $`D + A` on the trivial
$`G`-torsor over $`B` ({forward}`Derivation.pointGauge`). It is a left action,
$`\operatorname{gauge}(g(h), A) = \operatorname{gauge}(g, \operatorname{gauge}(h, A))`, and $`g`
carries $`A` to $`A'` exactly when $`g` solves the linear differential equation
$`D \circ g = g \star A - A' \star g`. Both constructions are natural in $`B` along algebra maps
intertwining the derivations.

For $`B = R(\!(t)\!)` and $`D = d/dt`, this is the gauge action of the formal loop group
$`G(R(\!(t)\!))` on connections $`d + A\,dt` on the punctured formal disc, over every coefficient
algebra $`R`, nonreduced ones included.

## Main definitions

* {forward}`Derivation.pointRightLogDeriv` applied to $`D` and $`g`: the right logarithmic
  derivative $`(D \circ g) \star g^{-1}`.
* {forward}`Derivation.pointGauge` applied to $`D`, $`g` and $`A`: the gauge action
  $`\operatorname{Ad}(g, A) - \operatorname{dlog}(g)`.
* {forward}`Derivation.pointGaugeMulAction` applied to $`D`: the gauge action as a
  {name}`MulAction`, installed locally.
* {forward}`Derivation.pointGaugeStabilizer` applied to $`D` and $`A`: the stabilizer of the
  connection $`D + A`.

## Main results

* {forward}`Derivation.pointRightLogDeriv_mul`: the crossed-homomorphism law.
* {forward}`Derivation.pointRightLogDeriv_eq_zero_iff`: $`\operatorname{dlog}(g) = 0` exactly when
  $`D \circ g = 0`.
* {forward}`Derivation.mapValue_pointRightLogDeriv`, {forward}`Derivation.mapValue_pointGauge`:
  naturality in the coefficient algebra.
* {forward}`Derivation.pointGauge_one`, {forward}`Derivation.pointGauge_mul`: the gauge action is a
  left action.
* {forward}`Derivation.pointGauge_eq_iff`: gauge transformations are the solutions of a linear
  differential equation.
* {forward}`Derivation.pointGauge_of_isCocomm`: for a commutative group the gauge action is
  translation by $`-\operatorname{dlog}(g)`.

## References

* E. Frenkel, _Langlands correspondence for loop groups_, Cambridge Stud. Adv. Math. 103 (2007),
  §1.2.4, (1.2-4), and §1.2.6, (1.2-7).
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §1.1, (1.2).
-/

public section

open TauCeti WithConv

namespace Derivation

section CommSemiring

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring B] [Algebra R B] (D : Derivation R B B)

/-- The convolution $`(D \circ g) \star g^{-1}` satisfies the Leibniz rule at the counit:
composed with the multiplication of {lean}`H` it is $`1 \boxtimes \delta + \delta \boxtimes 1`. -/
private lemma toConv_dlog_comp_mul' (g : WithConv (H →ₐ[R] B)) :
    toConv ((toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv ∘ₗ LinearMap.mul' R H) =
      mulTensor 1 (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap) +
        mulTensor (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
          toConv (g⁻¹).ofConv.toLinearMap) 1 := by
  have h := LinearMap.convMul_comp_coalgHom_distrib
    (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)) (toConv ((g⁻¹).ofConv.toLinearMap))
    (_root_.Bialgebra.mulCoalgHom R H)
  have hmul : (_root_.Bialgebra.mulCoalgHom R H).toLinearMap = LinearMap.mul' R H :=
    _root_.Bialgebra.toLinearMap_mulCoalgHom
  rw [hmul] at h
  rw [h, toConv_ofConv, ofConv_toConv, LinearMap.comp_assoc,
    D.toConv_comp_toLinearMap_comp_mul' g.ofConv,
    ofConv_toConv, AlgHom.toConv_toLinearMap_comp_mul' (g⁻¹).ofConv, add_mul,
    WithConv.mulTensor_convMul, WithConv.mulTensor_convMul, algHom_toConv_mul_toConv_inv]

/-- *The right logarithmic derivative of a point* $`g \in G(B)` along a derivation {lean}`D` of
{lean}`B`: the tangent vector $`\operatorname{dlog}(g) = (D \circ g) \star g^{-1}` at the identity,
obtained by translating the derivative $`D \circ g` of {lean}`g` back to the identity by the
convolution inverse of {lean}`g`.
-/
noncomputable def pointRightLogDeriv (g : WithConv (H →ₐ[R] B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  ofConvLeibnizOfApplyOneEqZero
    (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap)
    -- Both factors evaluate at `1` factorwise since `comul 1 = 1 ⊗ 1`, and `D 1 = 0`.
    (by simp [LinearMap.convMul_apply, Algebra.TensorProduct.one_def])
    (toConv_dlog_comp_mul' D g)

/-- The right logarithmic derivative is the convolution $`(D \circ g) \star g^{-1}`, transported
into the counit algebra. -/
theorem pointRightLogDeriv_apply (g : WithConv (H →ₐ[R] B)) (a : H) :
    D.pointRightLogDeriv g a = (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm
      ((toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv a) :=
  ofConvLeibnizOfApplyOneEqZero_apply _ _ _ a

/-- The right logarithmic derivative, valuewise in the coefficient algebra. -/
theorem algEquivSelf_pointRightLogDeriv_apply (g : WithConv (H →ₐ[R] B)) (a : H) :
    Bialgebra.CounitAlgebra.algEquivSelf R H B (D.pointRightLogDeriv g a) =
      (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv a := by
  rw [pointRightLogDeriv_apply, AlgEquiv.apply_symm_apply]

/-- The right logarithmic derivative, read in the coefficient algebra, is the convolution
$`(D \circ g) \star g^{-1}`. -/
theorem toConv_algEquivSelf_comp_pointRightLogDeriv (g : WithConv (H →ₐ[R] B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ↑(D.pointRightLogDeriv g)) =
      toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe,
    algEquivSelf_pointRightLogDeriv_apply]

/-- Two tangent vectors agree exactly when they agree after identifying the counit algebra with
the coefficient algebra. -/
private lemma toConv_algEquivSelf_comp_inj
    {d d' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (d : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) =
      toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        (d' : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) ↔ d = d' :=
  ⟨fun h => Derivation.ext fun a => (Bialgebra.CounitAlgebra.algEquivSelf R H B).injective
    (LinearMap.congr_fun (congrArg ofConv h) a), fun h => h ▸ rfl⟩

/-- The adjoint action of a point $`g \in G(B)`, read in the coefficient algebra, is the
convolution conjugation $`g \star d \star g^{-1}`. -/
theorem toConv_algEquivSelf_comp_adDerivation (g : WithConv (H →ₐ[R] B))
    (d : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
        ↑(adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) d)) =
      toConv g.ofConv.toLinearMap *
        toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ ↑d) *
          toConv (g⁻¹).ofConv.toLinearMap := by
  -- The distributivity lemma is stated for the linear map of an `AlgHom`, so first
  -- rewrite the linear map of the `AlgEquiv` as that of its underlying `AlgHom`.
  rw [coe_adDerivation_linearMap, ← map_inv, ← AlgEquiv.toLinearEquiv_toLinearMap,
    ← AlgEquiv.toAlgHom_toLinearMap, LinearMap.algHom_comp_convMul_distrib, ofConv_toConv,
    LinearMap.algHom_comp_convMul_distrib, ofConv_toConv, toConv_ofConv]
  simp only [AlgEquiv.toAlgHom_toLinearMap, WithConv.algEquivSelf_comp_pointsMulEquiv_symm]

/-- The identity point has zero logarithmic derivative. -/
@[simp]
theorem pointRightLogDeriv_one : D.pointRightLogDeriv (1 : WithConv (H →ₐ[R] B)) = 0 := by
  have h : toConv ((D : B →ₗ[R] B) ∘ₗ (1 : WithConv (H →ₐ[R] B)).ofConv.toLinearMap) = 0 := by
    refine ofConv_injective (LinearMap.ext fun a => ?_)
    simp [AlgHom.convOne_apply]
  apply toConv_algEquivSelf_comp_inj.mp
  rw [toConv_algEquivSelf_comp_pointRightLogDeriv, h, zero_mul]
  simp

/-- *The logarithmic derivative is a crossed homomorphism* for the adjoint action:
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g, \operatorname{dlog}(h))`.
-/
theorem pointRightLogDeriv_mul (g h : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv (g * h) =
      D.pointRightLogDeriv g +
        adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g)
          (D.pointRightLogDeriv h) := by
  apply toConv_algEquivSelf_comp_inj.mp
  have hgh : (g * h).ofConv.toLinearMap =
      (toConv g.ofConv.toLinearMap * toConv h.ofConv.toLinearMap).ofConv := by
    rw [← AlgHom.toLinearMap_convMul, ofConv_toConv]
  rw [Derivation.coe_add_linearMap, LinearMap.comp_add, toConv_add,
    toConv_algEquivSelf_comp_adDerivation, toConv_algEquivSelf_comp_pointRightLogDeriv,
    toConv_algEquivSelf_comp_pointRightLogDeriv, toConv_algEquivSelf_comp_pointRightLogDeriv,
    hgh, Derivation.toConv_comp_convMul, toConv_ofConv, toConv_ofConv, mul_inv_rev,
    AlgHom.toLinearMap_convMul]
  set tg := toConv g.ofConv.toLinearMap
  set th := toConv h.ofConv.toLinearMap
  calc (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * th +
          tg * toConv ((D : B →ₗ[R] B) ∘ₗ h.ofConv.toLinearMap)) *
        (toConv (h⁻¹).ofConv.toLinearMap * toConv (g⁻¹).ofConv.toLinearMap)
      = toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
            (th * toConv (h⁻¹).ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap +
          tg * (toConv ((D : B →ₗ[R] B) ∘ₗ h.ofConv.toLinearMap) *
            toConv (h⁻¹).ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap := by
        simp only [add_mul, mul_assoc]
    _ = _ := by rw [algHom_toConv_mul_toConv_inv, mul_one]

/-- *Horizontal points*: the logarithmic derivative of {lean}`g` vanishes exactly when {lean}`g` is
killed by {lean}`D`, that is, when every coordinate of {lean}`g` is a constant for {lean}`D`. -/
theorem pointRightLogDeriv_eq_zero_iff (g : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv g = 0 ↔ (D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap = 0 := by
  constructor
  · intro h0
    have h := toConv_algEquivSelf_comp_pointRightLogDeriv D g
    rw [h0, Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero] at h
    apply toConv_injective
    calc toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)
        = toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) * toConv (g⁻¹).ofConv.toLinearMap *
            toConv g.ofConv.toLinearMap := by
          rw [mul_assoc, algHom_toConv_inv_mul_toConv, mul_one]
      _ = 0 := by rw [← h, zero_mul]
  · intro h0
    apply toConv_algEquivSelf_comp_inj.mp
    rw [toConv_algEquivSelf_comp_pointRightLogDeriv, h0, toConv_zero, zero_mul,
      Derivation.coe_zero_linearMap, LinearMap.comp_zero, toConv_zero]

section Naturality

variable {C : Type*} [CommSemiring C] [Algebra R C]

/-- The convolution $`(D \circ g) \star g^{-1}` is natural in the coefficient algebra, along an
algebra map $`\varphi : B \to C` intertwining the derivations {lean}`D` of {lean}`B` and {lean}`D'`
of {lean}`C`. -/
private lemma toConv_comp_convMul_inv (φ : B →ₐ[R] C) (D' : Derivation R C C)
    (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B)) :
    toConv (φ.toLinearMap ∘ₗ (toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) *
        toConv (g⁻¹).ofConv.toLinearMap).ofConv) =
      toConv ((D' : C →ₗ[R] C) ∘ₗ (AlgHom.mapValue φ g).ofConv.toLinearMap) *
        toConv ((AlgHom.mapValue φ g)⁻¹).ofConv.toLinearMap := by
  rw [LinearMap.algHom_comp_convMul_distrib, toConv_ofConv, ← map_inv]
  exact congrArg₂ (· * ·) (congrArg toConv (LinearMap.ext fun x => by simp [hφ]))
    (congrArg toConv (LinearMap.ext fun x => by simp))

/-- *Naturality of the logarithmic derivative* in the coefficient algebra: along an algebra map
$`\varphi : B \to C` intertwining the derivations {lean}`D` of {lean}`B` and {lean}`D'` of
{lean}`C`, the logarithmic derivative of the image of {lean}`g` is the image of the logarithmic
derivative of {lean}`g`. -/
theorem mapValue_pointRightLogDeriv (φ : B →ₐ[R] C) (D' : Derivation R C C)
    (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B)) :
    mapValue φ (D.pointRightLogDeriv g) = D'.pointRightLogDeriv (AlgHom.mapValue φ g) := by
  ext a
  have h := LinearMap.congr_fun (congrArg ofConv (toConv_comp_convMul_inv D φ D' hφ g)) a
  rw [ofConv_toConv, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  apply (Bialgebra.CounitAlgebra.algEquivSelf R H C).injective
  rw [algEquivSelf_pointRightLogDeriv_apply, mapValue_apply,
    Bialgebra.CounitAlgebra.algEquivSelf_map, algEquivSelf_pointRightLogDeriv_apply, h]

end Naturality

end CommSemiring

section CommRing

variable {R H B : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- The logarithmic derivative of an inverse:
$`\operatorname{dlog}(g^{-1}) = -\operatorname{Ad}(g^{-1}, \operatorname{dlog}(g))`. -/
theorem pointRightLogDeriv_inv (g : WithConv (H →ₐ[R] B)) :
    D.pointRightLogDeriv g⁻¹ =
      -adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g⁻¹)
        (D.pointRightLogDeriv g) := by
  have h := D.pointRightLogDeriv_mul g⁻¹ g
  rw [inv_mul_cancel, pointRightLogDeriv_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- *The gauge action* of a point $`g \in G(B)` on a tangent vector {lean}`A`, read as the
connection $`D + A` on the trivial $`G`-torsor over {lean}`B`:
$`\operatorname{gauge}(g, A) = \operatorname{Ad}(g, A) - \operatorname{dlog}(g)`. -/
noncomputable def pointGauge (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Derivation R H (Bialgebra.CounitAlgebra R H B) :=
  adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) A -
    D.pointRightLogDeriv g

theorem pointGauge_def (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A =
      adDerivation B ((Bialgebra.CounitAlgebra.pointsMulEquiv R H B).symm g) A -
        D.pointRightLogDeriv g :=
  (rfl)

/-- The gauge transform of the trivial connection {lean}`D` by {lean}`g` is
$`D - \operatorname{dlog}(g)`. -/
@[simp]
theorem pointGauge_zero (g : WithConv (H →ₐ[R] B)) :
    D.pointGauge g 0 = -D.pointRightLogDeriv g := by
  rw [pointGauge_def, ← adRepresentation_apply, map_zero, zero_sub]

/-- For a cocommutative Hopf algebra the adjoint action is trivial, so the gauge action is the
translation $`A \mapsto A - \operatorname{dlog}(g)`. -/
theorem pointGauge_of_isCocomm [_root_.Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g A = A - D.pointRightLogDeriv g := by
  rw [pointGauge_def, adDerivation_eq_self_of_isCocomm]

/-- The identity point acts trivially by gauge transformations. -/
@[simp]
theorem pointGauge_one (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge 1 A = A := by
  rw [pointGauge_def, map_one, ← adRepresentation_apply, map_one, pointRightLogDeriv_one,
    sub_zero, one_apply_eq_self]

/-- *The gauge action is a left action*:
$`\operatorname{gauge}(g(h), A) = \operatorname{gauge}(g, \operatorname{gauge}(h, A))`. -/
theorem pointGauge_mul (g h : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge (g * h) A = D.pointGauge g (D.pointGauge h A) := by
  simp only [pointGauge_def, ← adRepresentation_apply, map_mul, pointRightLogDeriv_mul,
    mul_apply_eq_comp, map_sub]
  abel

@[simp]
theorem pointGauge_inv_pointGauge (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g⁻¹ (D.pointGauge g A) = A := by
  rw [← pointGauge_mul, inv_mul_cancel, pointGauge_one]

@[simp]
theorem pointGauge_pointGauge_inv (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    D.pointGauge g (D.pointGauge g⁻¹ A) = A := by
  rw [← pointGauge_mul, mul_inv_cancel, pointGauge_one]

/-- *Gauge transformations solve a linear differential equation*: {lean}`g` carries {lean}`A` to
{lean}`A'` exactly when $`D \circ g = g \star A - A' \star g`, with {lean}`A` and {lean}`A'` read in
the coefficient algebra. -/
theorem pointGauge_eq_iff {g : WithConv (H →ₐ[R] B)}
    {A A' : Derivation R H (Bialgebra.CounitAlgebra R H B)} :
    D.pointGauge g A = A' ↔
      toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap) =
        toConv g.ofConv.toLinearMap *
            toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
              (A : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) -
          toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H B).toLinearMap ∘ₗ
              (A' : H →ₗ[R] Bialgebra.CounitAlgebra R H B)) *
            toConv g.ofConv.toLinearMap := by
  rw [← toConv_algEquivSelf_comp_inj, pointGauge_def, Derivation.coe_sub_linearMap,
    LinearMap.comp_sub, toConv_sub, toConv_algEquivSelf_comp_adDerivation,
    toConv_algEquivSelf_comp_pointRightLogDeriv]
  set tg := toConv g.ofConv.toLinearMap
  set tgi := toConv (g⁻¹).ofConv.toLinearMap
  set Dg := toConv ((D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap)
  constructor
  · intro h
    rw [← h, sub_mul, mul_assoc (tg * _), algHom_toConv_inv_mul_toConv, mul_one, mul_assoc Dg,
      algHom_toConv_inv_mul_toConv, mul_one, sub_sub_cancel]
  · intro h
    rw [h, sub_mul, mul_assoc _ tg, algHom_toConv_mul_toConv_inv, mul_one, sub_sub_cancel]

/-- *Naturality of the gauge action* in the coefficient algebra, along an algebra map
$`\varphi : B \to C` intertwining the derivations {lean}`D` of {lean}`B` and {lean}`D'` of
{lean}`C`. -/
theorem mapValue_pointGauge {C : Type*} [CommRing C] [Algebra R C] (φ : B →ₐ[R] C)
    (D' : Derivation R C C) (hφ : ∀ b, D' (φ b) = φ (D b)) (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    mapValue φ (D.pointGauge g A) = D'.pointGauge (AlgHom.mapValue φ g) (mapValue φ A) := by
  rw [pointGauge_def, pointGauge_def, map_sub, mapValue_adDerivation,
    Bialgebra.CounitAlgebra.mapValue_pointsMulEquiv_symm_apply,
    mapValue_pointRightLogDeriv D φ D' hφ]

/-- The gauge action of $`G(B)` on the connections $`D + A`, packaged as a multiplicative action. It
depends on the derivation {lean}`D`, so it is not an instance; install it locally to use the orbit
and stabilizer API of {name}`MulAction`. -/
@[instance_reducible]
noncomputable def pointGaugeMulAction :
    MulAction (WithConv (H →ₐ[R] B)) (Derivation R H (Bialgebra.CounitAlgebra R H B)) where
  smul := D.pointGauge
  one_smul := D.pointGauge_one
  mul_smul := D.pointGauge_mul

/-- The scalar action of {name}`Derivation.pointGaugeMulAction` is the gauge action. -/
theorem pointGauge_smul_def (g : WithConv (H →ₐ[R] B))
    (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    letI := D.pointGaugeMulAction (H := H)
    g • A = D.pointGauge g A :=
  (rfl)

/-- The stabilizer of the connection $`D + A` under the gauge action: its automorphisms as a
connection on the trivial torsor. It is the {name}`MulAction.stabilizer` of
{name}`Derivation.pointGaugeMulAction`. -/
noncomputable def pointGaugeStabilizer (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    Subgroup (WithConv (H →ₐ[R] B)) :=
  letI := D.pointGaugeMulAction (H := H)
  MulAction.stabilizer (WithConv (H →ₐ[R] B)) A

/-- The gauge stabilizer is the {name}`MulAction.stabilizer` of
{name}`Derivation.pointGaugeMulAction`, so the orbit-stabilizer API of {name}`MulAction` applies to
it. -/
theorem stabilizer_pointGaugeMulAction (A : Derivation R H (Bialgebra.CounitAlgebra R H B)) :
    letI := D.pointGaugeMulAction (H := H)
    MulAction.stabilizer (WithConv (H →ₐ[R] B)) A = D.pointGaugeStabilizer A :=
  (rfl)

@[simp]
theorem mem_pointGaugeStabilizer_iff {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}
    {g : WithConv (H →ₐ[R] B)} : g ∈ D.pointGaugeStabilizer A ↔ D.pointGauge g A = A :=
  Iff.rfl

/-- The automorphisms of the trivial connection {lean}`D` are the horizontal points, those killed
by {lean}`D`. -/
theorem mem_pointGaugeStabilizer_zero_iff {g : WithConv (H →ₐ[R] B)} :
    g ∈ D.pointGaugeStabilizer 0 ↔ (D : B →ₗ[R] B) ∘ₗ g.ofConv.toLinearMap = 0 := by
  rw [mem_pointGaugeStabilizer_iff, pointGauge_zero, neg_eq_zero, pointRightLogDeriv_eq_zero_iff]

end CommRing

end Derivation
