/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.RiemannRelation
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.AnalyticFamily
public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap.PaddedDatum
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of theta coordinates along a Riemann tuple

Let $`x = (\beta_Y, Q, B)` be a polarized period map for PEL data $`D` which is a theta torus
({name}`TauCeti.PolarizedPeriodMap.IsThetaTorus`), so that multiplication by
$`\operatorname{conj}(c)` is adjoint to multiplication by $`c \in \mathcal{O}_E` for $`B`. Let $`r`
be the padded norm of $`D`, $`T[r]` the $`r`-torsion of $`T`, $`a_t` the point over a torsion class
$`t` and $`\theta_t` the theta coordinates of a function $`\vartheta`.

For families $`a, b : K \to \mathcal{O}_E` with $`\sum_k \operatorname{conj}(a_k) a_k = r` and
$`\sum_k \operatorname{conj}(a_k) b_k = 0`, the maps $`z \mapsto a_k z` and the vectors $`b_k w` form a Riemann tuple
from $`B` to $`r B` ({forward}`TauCeti.PolarizedPeriodMap.IsThetaTorus.isRiemannTuple`). For
$`\mu : K \to T` and $`w \in V` the *theta product* is $`P(\mu; z) = \prod_k \theta_{\mu_k}(a_k z + b_k w)`
({forward}`TauCeti.PolarizedPeriodMap.thetaProduct`). If $`\vartheta` is a theta function of
$`(B, \chi_D)` for $`\Lambda_{T[r]}` and $`\sum_k \operatorname{conj}(a_k) \mu_k = t`, then $`P(\mu; \cdot)` is a theta
function of the datum of degree $`r` twisted by the character $`l \mapsto \exp(2\pi i E_B(a_t, l))` of
$`\Lambda_{T[r]}` ({forward}`TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`).
Products with the same $`t` thus lie in one theta space.

The twisted-translation law needs no theta-torus assumption. Let $`x` be any polarized period map,
$`\vartheta` a theta function of $`(B, \chi_D)` for $`\Lambda_0` and $`\sum_k \operatorname{conj}(a_k) a_k = m` any
norm sum. For $`y` over $`s \in T`, the twisted translation of the $`k`-th theta-coordinate factor
by $`a_k Q y` turns $`P(\mu)` into a phase times $`P(a s + \mu)`
({forward}`TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`). These two results are the
input of Riemann's theta relation.

## Main definitions and results

* {forward}`TauCeti.PolarizedPeriodMap.thetaProduct`: the product
  $`z \mapsto \Pi_k \theta_{\mu_k} (a_k z + b_k w)`.
* {forward}`TauCeti.PolarizedPeriodMap.IsThetaTorus.isRiemannTuple`: the Riemann tuple
  $`(a_k, b_k w)`.
* {forward}`TauCeti.PolarizedPeriodMap.IsThetaTorus.thetaProduct_mem_thetaSpace`: theta products are
  theta functions of the twisted datum of degree $`r`.
* {forward}`TauCeti.PolarizedPeriodMap.prod_twistedTranslate_thetaCoord`: applying the twisted
  translation by $`a_k Q y` to the $`k`-th factor turns $`P(\mu)` into a phase times
  $`P(a s + \mu)`.

## Attribution

Adapted from the source's theta product definition, the source's Riemann tuple predicate,
the source's lemma on the theta shift of a theta product,
the source's lemma on the theta shift of a theta product by a period point and the theta-space step of
the source's Riemann relation theorem (file
src/Lib/Shimura/ThetaNormality/RiemannRelation.lean, the folder grh of grh-lean,
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean,
commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic, PBC). Here the product is
shown to be a theta function by the Riemann tuple lemmas, and $`\vartheta` is any theta function for
$`\Lambda_{T[r]}`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

noncomputable section

open Module IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField
  TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V) {K : Type*} [Fintype K]

/-- The *theta product* $`z \mapsto \Pi_k \theta_{\mu_k} (a_k z + b_k w)` of the theta coordinates
$`\theta_s` of {lean}`ϑ`, where $`\mathcal{O}_E` acts on {lean}`V` through $`Q`. -/
def thetaProduct (ϑ : V → ℂ) (a b : K → 𝓞 E) (μ : K → D.dualTorsion) (w : V) : V → ℂ :=
  fun z ↦ ∏ k, x.thetaCoord ϑ (μ k)
    (x.scalarAction (algebraMap (𝓞 E) E (a k)) z + x.scalarAction (algebraMap (𝓞 E) E (b k)) w)

/-- The defining formula of {name}`TauCeti.PolarizedPeriodMap.thetaProduct`. -/
theorem thetaProduct_def (ϑ : V → ℂ) (a b : K → 𝓞 E) (μ : K → D.dualTorsion) (w : V) :
    x.thetaProduct ϑ a b μ w = fun z ↦ ∏ k, x.thetaCoord ϑ (μ k)
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) z +
        x.scalarAction (algebraMap (𝓞 E) E (b k)) w) :=
  (rfl)

variable {x}

/-- *The Riemann tuples of a theta torus.* If $`\sum_k \operatorname{conj}(a_k) a_k = r` and $`\sum_k \operatorname{conj}(a_k) b_k = 0`
in $`\mathcal{O}_E`, then multiplication by the $`a_k` and the vectors $`b_k w` form a Riemann tuple
from $`B` to $`r B`. The theta-torus condition supplies the adjointness of the
$`\mathcal{O}_E`-action for $`B`. -/
theorem IsThetaTorus.isRiemannTuple (hx : x.IsThetaTorus) {a b : K → 𝓞 E}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (hb : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * b k = 0) (w : V) :
    IsRiemannTuple (fun _ ↦ x.form) (D.paddedNorm • x.form)
      (fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (a k)))
      (fun k ↦ x.scalarAction (algebraMap (𝓞 E) E (b k)) w) := by
  let : Star (𝓞 E) := ⟨IsCMField.ringOfIntegersComplexConj E⟩
  have hs (c : 𝓞 E) : star c = IsCMField.ringOfIntegersComplexConj E c := rfl -- the local star
  refine .of_sum_star_mul (F := x.scalarAction.comp (algebraMap (𝓞 E) E))
    (fun c u v ↦ (hx.form_scalarAction c u v).trans ?_) ha hb w
  simp only [RingHom.comp_apply, hs, ← RingOfIntegers.coe_eq_algebraMap,
    IsCMField.coe_ringOfIntegersComplexConj, IsCMField.star_eq_complexConj]

/-- *Theta products are theta functions.* Let {lean}`x` be a theta torus, {lean}`ϑ` a theta function
of $`(B, \chi_D)` for $`\Lambda_{T[r]}`, $`a, b : K \to \mathcal{O}_E` with $`\sum_k \operatorname{conj}(a_k) a_k = r`
and $`\sum_k \operatorname{conj}(a_k) b_k = 0`, and $`\mu : K \to T` with $`\sum_k \operatorname{conj}(a_k) \mu_k = t`. Then the theta
product $`z \mapsto \Pi_k \theta_{\mu_k} (a_k z + b_k w)` is a theta function of the datum
$`r (B, \chi_D)` of degree $`r` twisted by the character $`l \mapsto \exp(2\pi i E_B(a_t, l))` of
$`\Lambda_{T[r]}`. The theta-torus condition supplies the adjointness of the $`\mathcal{O}_E`-action
for $`B`. -/
theorem IsThetaTorus.thetaProduct_mem_thetaSpace (hx : x.IsThetaTorus) {ϑ : V → ℂ}
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.rTorsion)
      (x.latticeOver_mono D.rTorsion_le_lagrangian)).thetaSpace) {a b : K → 𝓞 E}
    (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = D.paddedNorm)
    (hb : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * b k = 0)
    {μ : K → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) •
      (μ k : n → AdeleQuotient (𝓞 E) E) = t) (w : V) :
    x.thetaProduct ϑ a b μ w ∈ (x.paddedAppellHumbertData + AppellHumbertData.ofAddChar
      ((x.appellHumbertData (x.latticeOver D.rTorsion)
        (x.latticeOver_mono D.rTorsion_le_lagrangian)).riemannChar
          (x.liftPoint t))).thetaSpace := by
  set D₀ := x.appellHumbertData (x.latticeOver D.rTorsion)
    (x.latticeOver_mono D.rTorsion_le_lagrangian)
  let β := x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
  rw [thetaProduct_def]
  refine IsRiemannTuple.prod_mem_thetaSpace (D := fun k ↦ D₀ + AppellHumbertData.ofAddChar
    (D₀.riemannChar (x.liftPoint (μ k)))) ?_ (fun k _ ↦ scalarAction_mem_latticeOver_rTorsion _)
    (fun l ↦ ?_) fun k ↦ thetaCoord_mem_thetaSpace_add_ofAddChar D.rTorsion_le_lagrangian hϑ _
  · simp only [AppellHumbertData.form_add_ofAddChar, form_paddedAppellHumbertData, D₀,
      form_appellHumbertData]
    exact hx.isRiemannTuple ha hb w
  -- the multipliers give `χ_D (l) ^ r`, the twists give `exp (2πi E_B (a_t, l))`
  have hβ (k : K) : x.scalarAction (algebraMap (𝓞 E) E (a k)) (β l) =
      β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) := scalarAction_comm _ _ _
  have hχ : ∑ k, π * x.form.riemannForm (β (x.scalarAction (algebraMap (𝓞 E) E (a k)) l))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) l) =
        D.paddedNorm * (π * x.form.riemannForm (β l) l) := by
    simp only [← hβ, ← Finset.mul_sum, mul_left_comm, sum_riemannForm_scalarAction
      (a := fun k ↦ algebraMap (𝓞 E) E (a k))
      (by simpa [IsCMField.star_eq_complexConj] using congrArg (algebraMap (𝓞 E) E) ha)]
  simp only [AppellHumbertData.semichar_add, Pi.mul_apply, semichar_paddedAppellHumbertData_apply,
    AppellHumbertData.semichar_ofAddChar, AppellHumbertData.riemannChar_apply, D₀,
    semichar_appellHumbertData_apply, riemannForm_appellHumbertData, Finset.prod_mul_distrib,
    prod_circleExp_riemannForm_liftPoint (μ := fun k ↦ (μ k : n → AdeleQuotient (𝓞 E) E)) ht
      (x.latticeOver_le_dualSubmodule_periodLattice
      (D.rTorsion_le_lagrangian.trans D.lagrangian_le_dualTorsion) l.property)]
  simp only [β] at hχ
  rw [← Circle.exp_sum, hχ, Circle.exp_natCast_mul]

/-- *Twisted translation of a theta product.* Let {lean}`ϑ` be a theta function of $`(B, \chi_D)`
for $`\Lambda_0`, $`\sum_k \operatorname{conj}(a_k) a_k = m`, $`\sum_k \operatorname{conj}(a_k) \mu_k = t`, and $`u = Q y` with
$`[y]_g = s \in T`. The twisted translation of each factor by $`a_k u` turns the product into
$`\exp(\pi i E_B(u, \beta_1 u))^m \exp(2\pi i E_B(a_t, \beta_1 u))` times the theta product for the indices
$`a_k s + \mu_k`. The phase depends on the $`\mu_k` only through {lean}`t`. -/
theorem prod_twistedTranslate_thetaCoord {ϑ : V → ℂ}
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {a : K → 𝓞 E} {m : ℕ} (ha : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) * a k = m)
    (b : K → 𝓞 E) {μ : K → D.dualTorsion} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • (μ k : n → AdeleQuotient (𝓞 E) E) = t)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (w z : V) :
    ∏ k, (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).twistedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) (x.periodPoint y)) (x.thetaCoord ϑ (μ k))
        (x.scalarAction (algebraMap (𝓞 E) E (a k)) z +
          x.scalarAction (algebraMap (𝓞 E) E (b k)) w) =
      ((Circle.exp (π * x.form.riemannForm (x.periodPoint y)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) ^ m *
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) : Circle) : ℂ) *
        x.thetaProduct ϑ a b (fun k ↦ a k • s + μ k) w z := by
  -- the theta law for each factor, at the point `a_k Q y = Q (a_k y)` over `a_k s`
  have hk (k : K) := twistedTranslate_thetaCoord hϑ (y := algebraMap (𝓞 E) E (a k) • y)
    (s := a k • s) (by rw [algebraMap_smul, map_smul, hy, PELData.coe_smul_dualTorsion]) (μ k)
  simp only [← scalarAction_periodPoint, bicharacter_apply] at hk
  set β := x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)
  set u := x.periodPoint y
  have hβ (k : K) : β (x.scalarAction (algebraMap (𝓞 E) E (a k)) u) =
      x.scalarAction (algebraMap (𝓞 E) E (a k)) (β u) := scalarAction_comm _ _ _
  have h₁ : ∏ k, Circle.exp (π * x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E (a k)) u)
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) (β u))) =
        Circle.exp (π * x.form.riemannForm u (β u)) ^ m := by
    rw [← Circle.exp_sum, ← Finset.mul_sum, sum_riemannForm_scalarAction
      (a := fun k ↦ algebraMap (𝓞 E) E (a k))
      (by simpa [IsCMField.star_eq_complexConj] using congrArg (algebraMap (𝓞 E) E) ha),
      mul_left_comm, Circle.exp_natCast_mul]
  have hu : β u ∈ x.form.riemannForm.dualSubmodule x.periodLattice := by
    rw [x.dualSubmodule_periodLattice]
    exact x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (by simp [u, hy])
  rw [thetaProduct_def]
  simp only [hk, hβ, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, ← Circle.coe_prod, h₁,
    prod_circleExp_riemannForm_liftPoint
    (μ := fun k ↦ (μ k : n → AdeleQuotient (𝓞 E) E)) ht hu, Circle.coe_mul]

end TauCeti.PolarizedPeriodMap
