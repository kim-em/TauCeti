/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.BaseChange
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Torus.Product
import TauCeti.FieldTheory.Finite.TensorProduct
import TauCeti.RingTheory.TensorProduct.BaseChange.Eval
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus identity for a base-changed label character

Let $`k \subseteq k'` be finite fields, $`q = |k|`, $`l = [k' : k]`, $`K \supseteq k'` a field with
a multiplicative character $`T`, and $`P \in k[X]` irreducible of degree $`m` with $`P(0) \ne 0`.
Let $`L` be a field of degree $`m` over $`k` with a root $`\alpha` of $`P`, and a $`k'`-algebra
homomorphism $`\varphi` from $`k' \otimes_{k} L` to $`K`. With $`x = \varphi(1 \otimes \alpha)` and
$`\theta = \theta_x` the character {name}`MulChar.thetaChar` of $`T` at $`q^m - 1` and $`x`, this
file proves the identity, for every class function $`Y` on the matrices over $`k'`,

```
⟨(-1)^m · Ξ_{P'} · μ, Y⟩_m = 𝔼_{t ∈ (k' ⊗ L)ˣ} conj (θ (φ (∏_{τ ∈ Gal(k'/k)} (τ ⊗ 1) t))) · Y(t·),
```

where $`P'` is the image of $`P` in $`k'[X]` and $`\Xi_{P'}` its label character over $`k'`
({forward}`TauCeti.HallAlgebra.rankInner_labelChar_map_fun_mul_moebius_eq_expect`). This is the
inner product formula under which the character of
$`\operatorname{GL}_m(k') \rtimes \operatorname{Gal}(k'/k)` induced from the norm linear character
on $`(k' \otimes L)^x \rtimes \operatorname{Gal}(k'/k)`
({name (scope := "TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift")}`TauCeti.HallAlgebra.exists_torus_induced_descendsTo`)
descends over $`k'` to $`(-1)^m \cdot \Xi_{P'} \cdot \mu`, for every degree $`[k' : k]` and every
$`m`.

## Proof

Put $`d = \gcd(m, l)`. Over $`k'`, $`P'` is its leading coefficient times the product of the $`d`
minimal polynomials of the $`x^{q^i}`, $`i < d`. This nonzero scalar does not affect the label
character, and the Green function of the $`i`-th factor is attached to the character
$`z \mapsto \theta(z^S)^{q^i}`, $`S = \sum_{j < l / d} q^{m j}`
({name}`TauCeti.HallAlgebra.labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow`,
{name}`TauCeti.HallAlgebra.greenTau_minpoly_pow_card_pow`). So the product torus identity
({name}`TauCeti.HallAlgebra.rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius`) writes the left
side as a mean over $`d` copies of the units of the field $`E = k'(x) \subseteq K`, of degree
$`m / d` over $`k'`.

The $`k'`-algebra isomorphism $`e : k' \otimes L \simeq E^d`,
$`a \otimes b \mapsto (a \cdot \varphi(1 \otimes b)^{q^{m - i}})_i`
({name}`TauCeti.FiniteField.tensorProductAlgEquivPi`) preserves similarity classes, and it matches
the characters through the norm formula
$`\varphi(\prod_{\tau} (\tau \otimes 1) t) = \prod_i (e(t)_i^S)^{q^i}`
({name}`TauCeti.FiniteField.map_prod_map_eq_prod_frobeniusTwist`).

## References

* T. Shintani, _Two remarks on irreducible characters of finite general linear groups_,
  J. Math. Soc. Japan *28* (1976), 396–414.
* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. *80*
  (1955), 402–447.
* The counterpart in grh-lean is the grh-lean theorem pairing a label character with a finite mean
  in [src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean][LiftingGreenCharacters] of grh-lean
  (https://github.com/lsernau/grh-lean at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic
  PBC), a pairing of a label character with a torus mean. Here the torus is the unit group of
  $`k' \otimes_{k} L`, and the identity is reduced to the product torus identity through the
  decomposition $`k' \otimes_{k} L \simeq k'(x)^{\gcd(m, l)}`.

[LiftingGreenCharacters]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Module Polynomial TauCeti.SimilarityClass
open scoped BigOperators ComplexConjugate TensorProduct

namespace TauCeti.HallAlgebra

/-- The pairing of $`(-1)^m \cdot \Xi_{P'} \cdot \mu` with {lean}`Y` is that of the product of the
Green functions of the factors of $`P'` over {lean}`k'` with $`Y \cdot \mu`. -/
private theorem rankInner_labelChar_map_fun_mul_moebius_eq_prod {k k' K : Type*} [Field k]
    [Finite k] [Field k'] [Fintype k'] [DecidableEq k'] [Algebra k k'] [Field K] [Algebra k K]
    [Algebra k' K] [IsScalarTower k k' K] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) {x : K} (hx : aeval x P = 0) (Y : HallAlgebra k') :
    rankInner P.natDegree
        (fun c ↦ (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c *
          moebius c) Y =
      rankInner P.natDegree (∏ i : Fin (Nat.gcd P.natDegree (finrank k k')),
        rankPart (P.natDegree / Nat.gcd P.natDegree (finrank k k')) (greenCuspidal (k := k') K
          fun z ↦ T.thetaChar (Nat.card k ^ P.natDegree - 1) x
            (z ^ ∑ j ∈ Finset.range (finrank k k' / Nat.gcd P.natDegree (finrank k k')),
              (Nat.card k ^ P.natDegree) ^ j) ^ (Nat.card k ^ (i : ℕ))))
        (fun c ↦ Y c * moebius c) := by
  rw [labelChar_map_eq_prod_greenTau_minpoly_pow_card_pow T hP hx]
  simp_rw [greenTau_minpoly_pow_card_pow T hP hP0 hx]
  rw [← Finset.smul_prod, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), rankInner_def, rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [smul_apply, map_mul, map_pow, map_neg, map_one, conj_moebius]
  -- The two signs `(-1) ^ m` cancel; the rest is a reordering of the factors.
  rw [← mul_assoc ((-1) ^ P.natDegree), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  ring

open IntermediateField in
/-- *The torus identity for a base-changed label character.* Let $`k \subseteq k'` be finite fields,
$`P \in k[X]` irreducible of degree $`m` with $`P(0) \ne 0`, {lean}`L` a field of degree $`m` over
{lean}`k` with a root {lean}`α` of {lean}`P`, and {lean}`φ : k' ⊗[k] L →ₐ[k'] K`. With
$`x = \varphi(1 \otimes \alpha)` and $`\theta = \theta_x`, the pairing in rank $`m` of
$`(-1)^m \cdot \Xi_{P'} \cdot \mu`, $`P'` the image of {lean}`P` in $`k'[X]`, with a class function
{lean}`Y` on the matrices over {lean}`k'` is the mean over $`t \in (k' \otimes_{k} L)^x` of
$`\operatorname{conj}\left(\theta\left(\varphi\left(\prod_{\tau \in \operatorname{Gal}(k'/k)} (\tau \otimes 1)(t)\right)\right)\right) \cdot Y(t\cdot)`.
-/
theorem rankInner_labelChar_map_fun_mul_moebius_eq_expect {k k' K L : Type*} [Field k]
    [Finite k] [Field k'] [Fintype k'] [DecidableEq k'] [Algebra k k'] [Field K] [Algebra k K]
    [Algebra k' K] [IsScalarTower k k' K] [Field L] [Finite L] [Algebra k L]
    [Fintype (k' ⊗[k] L)ˣ] (T : MulChar K ℂ) {P : k[X]} (hP : Irreducible P)
    (hP0 : P.coeff 0 ≠ 0) (hL : finrank k L = P.natDegree) (φ : k' ⊗[k] L →ₐ[k'] K) {α : L}
    (hα : aeval α P = 0) (Y : HallAlgebra k') :
    rankInner P.natDegree
        (fun c ↦ (-1) ^ P.natDegree * labelChar (k := k') T (P.map (algebraMap k k')) c *
          moebius c) Y =
      𝔼 t : (k' ⊗[k] L)ˣ, conj (T.thetaChar (Nat.card k ^ P.natDegree - 1) (φ (1 ⊗ₜ α))
          (φ (∏ τ : k' ≃ₐ[k] k', Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
        Y (ofEnd (Algebra.lmul k' (k' ⊗[k] L) t.val)) := by
  have := Fintype.ofFinite k
  set x := φ (1 ⊗ₜ α)
  set m := P.natDegree
  set d := Nat.gcd m (finrank k k')
  set E := k'⟮x⟯
  have hx := φ.aeval_map_one_tmul_eq_zero hα
  have hint := Polynomial.isIntegral_tower_top_of_aeval_eq_zero (k' := k') hP.ne_zero hx
  have : FiniteDimensional k' E := adjoin.finiteDimensional hint
  have : Finite E := Module.finite_of_finite k'
  -- The product torus identity over `k'`, on `d` copies of `E`.
  have hEdeg : finrank k' E = m / d := by
    rw [adjoin.finrank hint, hP.natDegree_minpoly_baseChange hx]
  have hsum : ∑ _i : Fin d, finrank k' E = m := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hEdeg,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have htorus := rankInner_prod_rankPart_greenCuspidal_fun_mul_moebius (k := k')
    (fun _ : Fin d ↦ E) (fun _ ↦ E.val) (fun i z ↦ T.thetaChar (Nat.card k ^ m - 1) x
      (z ^ ∑ j ∈ Finset.range (finrank k k' / d), (Nat.card k ^ m) ^ j) ^ (Nat.card k ^ (i : ℕ)))
    Y
  rw [hsum] at htorus
  simp only [hEdeg] at htorus
  rw [rankInner_labelChar_map_fun_mul_moebius_eq_prod T hP hP0 hx, htorus]
  -- Transport along the isomorphism `k' ⊗[k] L ≃ E ^ d`.
  let eA := TauCeti.FiniteField.tensorProductAlgEquivPi hP hL φ hα
  let eU : (k' ⊗[k] L)ˣ ≃ (Fin d → Eˣ) :=
    ((Units.mapEquiv eA.toMulEquiv).trans MulEquiv.piUnits).toEquiv
  have heU (t : (k' ⊗[k] L)ˣ) (i : Fin d) : ((eU t i : Eˣ) : E) = eA t i := by
    simp [eU, MulEquiv.piUnits]
  refine (Finset.expect_equiv eU (fun _ ↦ by simp) fun t _ ↦ ?_).symm
  congr 1
  · rw [← map_prod]
    congr 1
    rw [TauCeti.FiniteField.map_prod_map_eq_prod_frobeniusTwist hL φ, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [IntermediateField.coe_val, heU, TauCeti.FiniteField.coe_tensorProductAlgEquivPi_apply,
      Nat.card_eq_fintype_card, map_pow]
  · congr 1
    refine ofEnd_eq_of_apply_eq eA.toLinearEquiv fun a ↦ ?_
    rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', AlgEquiv.toLinearEquiv_apply, map_mul]
    exact congrArg (· * eA a) (funext fun i ↦ (heU t i).symm)

end TauCeti.HallAlgebra
