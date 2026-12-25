/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PolarizedPeriodMap
import TauCeti.Algebra.Group.AddChar.Order
import TauCeti.Analysis.Complex.AppellHumbert.SelfDual
import TauCeti.Analysis.Complex.Circle.BigOperators
import TauCeti.NumberTheory.NumberField.CMField.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Theta coordinates of a polarized period map and the theta law

Let $`x = (\beta_Y, Q, B)` be a polarized period map for $`g \in \operatorname{GL}_n(\mathbb{A}_f)`
and PEL data $`D` ({name}`TauCeti.PolarizedPeriodMap`), with Riemann form $`E_B`, lattices
$`\Lambda_S` over subgroups $`S \subseteq T_n = (\mathbb{A}_f/\hat{O})^n`, the subgroups
$`\Lambda \subseteq T` of $`D`, and $`\beta_1 = \#T \beta - \lfloor \#T / 2 \rfloor` acting on $`V`
as $`b`, the {name}`TauCeti.PolarizedPeriodMap.scalarAction` of $`x` by $`\beta_1`. Let
$`(B, \chi_D)` be the Appell–Humbert datum of $`x` for the period lattice $`\Lambda_0`
({name}`TauCeti.PolarizedPeriodMap.appellHumbertData`), with twisted translations $`T_u` and
normalised translations $`N_u = \exp(\pi i E_B(u, b u))^{-1} T_u`.

For $`t \in T_n` let $`a_t = Q y_t` ({forward}`TauCeti.PolarizedPeriodMap.liftPoint`) for a chosen
$`y_t \in E^n` with class $`[y_t]_g = t`. Two period points $`Q y`, $`Q z` differ by a vector of
$`\Lambda_0` exactly when $`[y]_g = [z]_g`, so $`Q y - a_t \in \Lambda_0` whenever $`[y]_g = t`, and
$`t \mapsto a_t` is additive modulo $`\Lambda_0`. The dual of $`\Lambda_0` for $`E_B` is
$`\Lambda_T`, so $`E_B (a, l)` is an integer for $`a \in \Lambda_T` and $`l \in \Lambda_0`, and
$`\exp(2\pi i E_B(a, w))` for $`w \in \Lambda_T` only depends on $`a` modulo $`\Lambda_0`
({name}`ContinuousLinearMap.circleExp_riemannForm_eq_of_sub_mem`).

*The character $`c_u`.* For $`u \in \Lambda_T`, $`t \mapsto c_u(t) = \exp(2\pi i E_B(a_t, b u))` is
a character of $`T` ({forward}`TauCeti.PolarizedPeriodMap.bicharacter`), since $`b u \in \Lambda_T`.
Writing $`b u = \beta(\#T u) - \lfloor \#T / 2 \rfloor u` with $`\beta(\#T u) \in \Lambda_0` shows
$`E_B(a, b u) \equiv -\lfloor \#T / 2 \rfloor E_B(a, u)` modulo $`\mathbb{Z}` for $`a \in \Lambda_T`
({name}`TauCeti.PolarizedPeriodMap.exists_riemannForm_scalarAction_rescaledBeta_eq`), which gives
the symmetry $`c_{a_s} (-t) = c_{a_t} (s)`. In $`u`, $`c_u` only depends on $`u` modulo $`\Lambda_0`
and is multiplicative. The values of $`c_u` are $`\#T`-th roots of unity, as for every character of
$`T`, and $`\exp(\pi i E_B(u, b u))` is a $`2 \#T`-th root of unity, as
$`\#T \Lambda_T \subseteq \Lambda_0`.

*Theta coordinates.* Let $`\vartheta` be a theta function of $`(B, \chi_D)` for $`\Lambda_0`, for
instance a generator of the line of theta functions for $`\Lambda_{\Lambda}`
({name}`TauCeti.PolarizedPeriodMap.finrank_thetaSpace_appellHumbertData_lagrangian`), which is a
theta function for $`\Lambda_0`
({name}`TauCeti.AppellHumbertData.thetaSpace_le_thetaSpace_restrict`). The *theta coordinate* at
$`t \in T` is $`\theta_t = N_{a_t} \vartheta` ({forward}`TauCeti.PolarizedPeriodMap.thetaCoord`). By
the Heisenberg law $`N_u N_v = \exp(2\pi i E_B(v, b u)) N_{u + v}` and the integrality above:

* $`\theta_t = N_{Q y} \vartheta` for every $`y \in E^n` representing $`t`, so $`\theta_t` does not
  depend on the choice of $`y_t`, and $`\theta_0 = \vartheta`;
* $`\theta_t` is again a theta function of $`(B, \chi_D)` for $`\Lambda_0`, nonzero if $`\vartheta`
  is;
* if $`\vartheta` is a theta function for $`\Lambda_{\Lambda}`, then
  $`\theta_s = \vartheta = \theta_0` for $`s \in \Lambda`;
* (_theta law_) for $`y \in E^n` with $`[y]_g = s \in T` and $`u = Q y`,
  $`N_u \theta_t = c_u (t) \theta_{s + t}`, that is
  $`T_u \theta_t = \exp(\pi i E_B(u, b u)) c_u(t) \theta_{s + t}`. On $`\Lambda_{\Lambda}` the
  factor $`\exp(\pi i E_B(u, b u))` is the multiplier $`\chi_D (u)`;
* if $`\vartheta` is a theta function for $`\Lambda_{\Lambda}`, then
  $`\theta_t (-z) = \varepsilon \theta_{-t} (z)` for a sign $`\varepsilon` that only depends on
  $`x`, as $`\chi_D^2 = 1` and the theta functions for the self-dual lattice $`\Lambda_{\Lambda}`
  form a line.

## Main definitions

* {forward}`TauCeti.PolarizedPeriodMap.liftPoint`: the point $`a_t = Q y_t` over $`t \in T_n`.
* {forward}`TauCeti.PolarizedPeriodMap.bicharacter`: the character $`c_u` of $`T`, for
  $`u \in \Lambda_T`.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord`: the theta coordinate
  $`\theta_t = N_{a_t} \vartheta`.

## Main results

* {forward}`TauCeti.PolarizedPeriodMap.exists_perm_add_liftPoint_sub_liftPoint_mem`: translations by
  $`\Lambda_S` permute the points over $`S` modulo $`\Lambda_0`, for every subgroup $`S`.
* {forward}`TauCeti.PolarizedPeriodMap.liftPoint_sum_smul_sub_mem_periodLattice`: $`a_t` is
  $`\mathcal{O}_E`-linear modulo $`\Lambda_0`.
* {forward}`TauCeti.PolarizedPeriodMap.prod_circleExp_riemannForm_liftPoint`: the twist of a product
  of $`\exp(2\pi i E_B(a_{\mu_k}, a_k v))` is $`\exp(2\pi i E_B(a_t, v))`.
* {forward}`TauCeti.PolarizedPeriodMap.bicharacter_apply_neg`: $`c_{a_s} (-t) = c_{a_t} (s)`.
* {forward}`TauCeti.PolarizedPeriodMap.bicharacter_congr`,
  {forward}`TauCeti.PolarizedPeriodMap.bicharacter_zero`,
  {forward}`TauCeti.PolarizedPeriodMap.bicharacter_add`: $`c_u` depends on $`u` modulo $`\Lambda_0`,
  $`c_0 = 1` and $`c_{u + v} = c_u c_v`.
* {forward}`TauCeti.PolarizedPeriodMap.bicharacter_apply_pow_natCard_eq_one`,
  {forward}`TauCeti.PolarizedPeriodMap.circleExp_pi_mul_riemannForm_pow_eq_one`: the factors of the
  theta law are roots of unity.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_smul`: $`\theta_t` is linear in $`\vartheta`.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_eq_normalizedTranslate`:
  $`\theta_t = N_{Q y} \vartheta` for every representative $`y` of $`t`;
  {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_zero`: $`\theta_0 = \vartheta`.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_mem_thetaSpace`,
  {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_ne_zero`: $`\theta_t` is a theta function for
  $`\Lambda_0`, nonzero if $`\vartheta` is.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_mem_thetaSpace_add_ofAddChar`: for $`\vartheta`
  for $`\Lambda_S`, $`\theta_t` is a theta function for $`\Lambda_S` twisted by $`a_t`.
* {forward}`TauCeti.PolarizedPeriodMap.span_thetaCoord_eq_thetaSpace`: if $`\vartheta \ne 0`, the
  $`\theta_t` span the theta functions for $`\Lambda_0`.
* {forward}`TauCeti.PolarizedPeriodMap.thetaCoord_eq_self_of_mem_lagrangian`:
  $`\theta_s = \vartheta` for $`s \in \Lambda`.
* {forward}`TauCeti.PolarizedPeriodMap.normalizedTranslate_thetaCoord`,
  {forward}`TauCeti.PolarizedPeriodMap.twistedTranslate_thetaCoord`: the theta law.
* {forward}`TauCeti.PolarizedPeriodMap.exists_sq_eq_one_and_forall_thetaCoord_apply_neg`: a sign
  $`\varepsilon` with $`\theta_t (-z) = \varepsilon \theta_{-t} (z)` for every theta function
  $`\vartheta` for $`\Lambda_{\Lambda}`.

## References

* Ported from
  [src/Lib/Shimura/ThetaModuli/PELThetaTori.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Shimura/ThetaModuli/PELThetaTori.lean)
  of https://github.com/leanprover-community/riemann-hypothesis at commit
  [bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0; descended from
  https://github.com/lsernau/grh-lean): the source's definition of the bicharacter, the source's
  lemma that the bicharacter at a negation equals its swap, the source's definition of the theta
  coordinates, the source's lemma that theta coordinates lie in the theta space, the source's lemma
  that theta coordinates are nonzero, the source's lemma on theta coordinates at points of the
  Lagrangian, the source's lemma expressing theta coordinates as normalized shifts, the source's
  lemma on theta shifts of theta coordinates, the source's lemma that the multiplier times the
  bicharacter is a root of unity, the source's lemma on the sign of theta coordinates under
  negation. Here the theta coordinates are attached to any theta function $`\vartheta` for
  $`\Lambda_0` rather than to a chosen generator of the line for $`\Lambda_{\Lambda}`, and the roots
  of unity are stated by their orders.
* {forward}`TauCeti.PolarizedPeriodMap.exists_perm_add_liftPoint_sub_liftPoint_mem` is adapted from
  the proof of the source's Riemann relation for theta tori in
  [src/Lib/Shimura/ThetaNormality/RiemannRelation.lean][RiemannRelation] of the folder
  [grh](https://github.com/lsernau/grh-lean/tree/72fead1/grh) of https://github.com/lsernau/grh-lean
  at commit [72fead1][grh-72fead1] (Apache 2.0, Copyright 2026 Anthropic, PBC).

[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[grh-72fead1]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
[RiemannRelation]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/ThetaNormality/RiemannRelation.lean
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing Real

namespace TauCeti.PolarizedPeriodMap

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {φ₀ : Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {D : PELData E Φ φ₀ n} {g : GL n 𝔸ᶠ[E]}
  {ℓ : Matrix n n ℂ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (x : PolarizedPeriodMap D g ℓ V)

/-! ### Points over torsion classes -/

/-- The *point over* $`t \in T_n`: the period point $`a_t = Q y_t` of a chosen $`y_t \in E^n` with
$`[y_t]_g = t`. -/
def liftPoint (t : n → AdeleQuotient (𝓞 E) E) : V :=
  x.periodPoint (Function.surjInv g.torsionClass_surjective t)

/-- $`a_t` is the period point $`Q y` of some $`y \in E^n` with $`[y]_g = t`. -/
theorem exists_periodPoint_eq_liftPoint (t : n → AdeleQuotient (𝓞 E) E) :
    ∃ y, g.torsionClass y = t ∧ x.periodPoint y = x.liftPoint t :=
  ⟨_, Function.surjInv_eq g.torsionClass_surjective t, rfl⟩

/-- $`Q y - a_t \in \Lambda_0` for every $`y \in E^n` with $`[y]_g = t`. -/
theorem periodPoint_sub_liftPoint_mem_periodLattice {y : n → E}
    {t : n → AdeleQuotient (𝓞 E) E} (hy : g.torsionClass y = t) :
    x.periodPoint y - x.liftPoint t ∈ x.periodLattice := by
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [← hza, periodPoint_sub_periodPoint_mem_periodLattice_iff, hy, hz]

/-- $`a_t \in \Lambda_S` exactly when $`t \in S`. -/
@[simp]
theorem liftPoint_mem_latticeOver {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    {t : n → AdeleQuotient (𝓞 E) E} : x.liftPoint t ∈ x.latticeOver S ↔ t ∈ S := by
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [← hza, periodPoint_mem_latticeOver, hz]

/-- $`a_t \in \Lambda_T` for $`t \in T`. -/
theorem liftPoint_mem_dualTorsion (t : D.dualTorsion) :
    x.liftPoint t ∈ x.latticeOver D.dualTorsion :=
  x.liftPoint_mem_latticeOver.mpr t.property

/-- The points over torsion classes are additive modulo $`\Lambda_0`:
$`a_{s + t} - (a_s + a_t) \in \Lambda_0`. -/
theorem liftPoint_add_sub_mem_periodLattice (s t : n → AdeleQuotient (𝓞 E) E) :
    x.liftPoint (s + t) - (x.liftPoint s + x.liftPoint t) ∈ x.periodLattice := by
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint s
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  have h := x.periodPoint_sub_liftPoint_mem_periodLattice (y := y + z) (t := s + t)
    (by rw [map_add, hy, hz])
  rw [map_add, hya, hza, ← neg_sub] at h
  exact neg_mem_iff.mp h

/-- $`\mathcal{O}_E`-linearity modulo $`\Lambda_0`: if $`\Sigma_k c_k \mu_k = t`, then
$`\Sigma_k c_k a_{\mu_k} - a_t \in \Lambda_0`. -/
theorem liftPoint_sum_smul_sub_mem_periodLattice {K : Type*} [Fintype K] (c : K → 𝓞 E)
    (μ : K → n → AdeleQuotient (𝓞 E) E) {t : n → AdeleQuotient (𝓞 E) E} (ht : ∑ k, c k • μ k = t) :
    ∑ k, x.scalarAction (algebraMap (𝓞 E) E (c k)) (x.liftPoint (μ k)) - x.liftPoint t ∈
      x.periodLattice := by
  choose y hy hya using fun k ↦ x.exists_periodPoint_eq_liftPoint (μ k)
  simp only [← hya, scalarAction_periodPoint, algebraMap_smul, ← map_sum]
  exact x.periodPoint_sub_liftPoint_mem_periodLattice (by simp [map_sum, map_smul, hy, ht])

variable {x} in
/-- *The twist of a theta product.* If {lean}`v` is dual to $`\Lambda_0` and
$`\sum_k \operatorname{conj}(a_k) \mu_k = t`, then
$`\prod_k \exp(2\pi i E_B(a_{\mu_k}, a_k v)) = \exp(2\pi i E_B(a_t, v))`, as
$`\sum_k \operatorname{conj}(a_k) a_{\mu_k}` is congruent to $`a_t` modulo $`\Lambda_0`. -/
theorem prod_circleExp_riemannForm_liftPoint {K : Type*} [Fintype K] {a : K → 𝓞 E}
    {μ : K → n → AdeleQuotient (𝓞 E) E} {t : n → AdeleQuotient (𝓞 E) E}
    (ht : ∑ k, IsCMField.ringOfIntegersComplexConj E (a k) • μ k = t)
    {v : V} (hv : v ∈ x.form.riemannForm.dualSubmodule x.periodLattice) :
    ∏ k, Circle.exp (2 * π * x.form.riemannForm (x.liftPoint (μ k))
      (x.scalarAction (algebraMap (𝓞 E) E (a k)) v)) =
        Circle.exp (2 * π * x.form.riemannForm (x.liftPoint t) v) := by
  rw [← x.form.circleExp_riemannForm_eq_of_sub_mem hv
    (x.liftPoint_sum_smul_sub_mem_periodLattice _ _ ht), ← Circle.exp_sum]
  -- `E_B (conj a_k a_{μ_k}, v) = E_B (a_{μ_k}, a_k v)`
  have h (k : K) : x.form.riemannForm (x.scalarAction (algebraMap (𝓞 E) E
      (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k))) v =
        x.form.riemannForm (x.liftPoint (μ k)) (x.scalarAction (algebraMap (𝓞 E) E (a k)) v) := by
    simpa only [← RingOfIntegers.coe_eq_algebraMap, IsCMField.star_eq_complexConj,
      IsCMField.coe_ringOfIntegersComplexConj, IsCMField.complexConj_apply_apply] using
      riemannForm_scalarAction_left x
        (algebraMap (𝓞 E) E (IsCMField.ringOfIntegersComplexConj E (a k))) (x.liftPoint (μ k)) v
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum, h]

/-- $`a_{-t} + a_t \in \Lambda_0`. -/
theorem liftPoint_neg_add_mem_periodLattice (t : n → AdeleQuotient (𝓞 E) E) :
    x.liftPoint (-t) + x.liftPoint t ∈ x.periodLattice := by
  have h := x.liftPoint_add_sub_mem_periodLattice (-t) t
  rw [neg_add_cancel] at h
  simpa using sub_mem (x.liftPoint_mem_latticeOver.mpr (zero_mem _)) h

/-- *Translations permute the points over {lean}`S` modulo $`\Lambda_0`.* For a subgroup {lean}`S`
and $`u \in \Lambda_S` there is a permutation $`e` of {lean}`S` with
$`u + a_s - a_{e s} \in \Lambda_0` for every $`s \in S`. -/
theorem exists_perm_add_liftPoint_sub_liftPoint_mem
    {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)} {u : V} (hu : u ∈ x.latticeOver S) :
    ∃ e : Equiv.Perm S, ∀ s : S, u + x.liftPoint s - x.liftPoint (e s) ∈ x.periodLattice := by
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp hu
  refine ⟨Equiv.addLeft ⟨_, hy⟩, fun s ↦ ?_⟩
  -- `Q y - a_t ∈ Λ_0` for `t = [y]_g`, and `a_{t + s} - (a_t + a_s) ∈ Λ_0`
  have h := sub_mem (x.periodPoint_sub_liftPoint_mem_periodLattice (y := y) rfl)
    (x.liftPoint_add_sub_mem_periodLattice (g.torsionClass y) s)
  convert h using 1
  simp only [Equiv.coe_addLeft, AddSubgroup.coe_add]
  abel

/-! ### The character $`c_u` of $`T` -/

/-- *The character $`c_u` of $`T`* for $`u \in \Lambda_T`:
$`c_u(t) = \exp(2\pi i E_B(a_t, \beta_1 u))`, where $`a_t` is the point over $`t`. It is a character
since $`\beta_1 u \in \Lambda_T` and $`a_{s + t} - a_s - a_t` lies in $`\Lambda_0`. -/
def bicharacter (u : x.latticeOver D.dualTorsion) : AddChar D.dualTorsion Circle where
  toFun t := Circle.exp (2 * π *
    x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u))
  map_zero_eq_one' := by
    rw [x.form.circleExp_riemannForm_eq_of_sub_mem (a' := 0)
      (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
        (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property)) (by simp)]
    simp
  map_add_eq_mul' s t := by
    rw [x.form.circleExp_riemannForm_eq_of_sub_mem (x.latticeOver_le_dualSubmodule_periodLattice
      le_rfl (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl u.property))
      (by simpa using x.liftPoint_add_sub_mem_periodLattice s t), map_add,
      LinearMap.add_apply, mul_add, Circle.exp_add]

/-- The defining formula of {name}`TauCeti.PolarizedPeriodMap.bicharacter`. -/
theorem bicharacter_apply (u : x.latticeOver D.dualTorsion) (t : D.dualTorsion) :
    x.bicharacter u t = Circle.exp (2 * π *
      x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) :=
  -- the definition of `bicharacter`
  (rfl)

/-- *Symmetry of the characters*: $`c_{a_s} (-t) = c_{a_t} (s)` for $`s, t \in T`. -/
theorem bicharacter_apply_neg (s t : D.dualTorsion) :
    x.bicharacter ⟨x.liftPoint s, x.liftPoint_mem_dualTorsion s⟩ (-t) =
      x.bicharacter ⟨x.liftPoint t, x.liftPoint_mem_dualTorsion t⟩ s := by
  have hs := x.liftPoint_mem_dualTorsion s
  have ht := x.liftPoint_mem_dualTorsion t
  -- `a_{-t}` may be replaced by `-a_t`, as the two differ by a vector of `Λ_0`
  have hneg : x.liftPoint ↑(-t) - -x.liftPoint t ∈ x.periodLattice := by
    simpa using x.liftPoint_neg_add_mem_periodLattice t
  obtain ⟨k₁, hk₁⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq (neg_mem ht) hs
  obtain ⟨k₂, hk₂⟩ := exists_riemannForm_scalarAction_rescaledBeta_eq hs ht
  rw [bicharacter_apply, bicharacter_apply, x.form.circleExp_riemannForm_eq_of_sub_mem
    (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hs)) hneg]
  -- both phases are `-⌊#T / 2⌋ E_B (a_s, a_t)` modulo `ℤ`, as `E_B (-a_t, a_s) = E_B (a_s, a_t)`
  have hswap : x.form.riemannForm (-x.liftPoint t) (x.liftPoint s) =
      x.form.riemannForm (x.liftPoint s) (x.liftPoint t) := by
    rw [map_neg, LinearMap.neg_apply, ContinuousLinearMap.riemannForm_swap, neg_neg]
  refine Circle.exp_eq_exp.mpr ⟨k₁ - k₂, ?_⟩
  rw [hk₁, hk₂, hswap]
  push_cast
  ring

/-- The values of $`c_u` are $`\#T`-th roots of unity, as for every character of $`T`. -/
theorem bicharacter_apply_pow_natCard_eq_one (u : x.latticeOver D.dualTorsion)
    (t : D.dualTorsion) : x.bicharacter u t ^ Nat.card D.dualTorsion = 1 :=
  (x.bicharacter u).pow_natCard_eq_one t

/-- For $`u \in \Lambda_T`, $`\exp(\pi i E_B(u, \beta_1 u))` is a $`2 \#T`-th root of unity, as
$`\#T u \in \Lambda_0` and $`\beta_1 u \in \Lambda_T` is dual to $`\Lambda_0`. -/
theorem circleExp_pi_mul_riemannForm_pow_eq_one {u : V} (hu : u ∈ x.latticeOver D.dualTorsion) :
    Circle.exp (π * x.form.riemannForm u (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u)) ^
      (2 * Nat.card D.dualTorsion) = 1 := by
  rw [pow_mul, ← Circle.exp_nsmul, two_nsmul, ← two_mul, ← mul_assoc]
  exact x.form.circleExp_riemannForm_pow_eq_one_of_nsmul_mem
    (x.latticeOver_le_dualSubmodule_periodLattice le_rfl
      (x.scalarAction_rescaledBeta_mem_latticeOver le_rfl hu))
    (x.natCard_nsmul_mem_periodLattice hu)

/-- $`c_u` only depends on {lean}`u` modulo $`\Lambda_0`, as
$`\beta_1 \Lambda_0 \subseteq \Lambda_0` and $`a_t \in \Lambda_T` is dual to $`\Lambda_0`. -/
theorem bicharacter_congr {u u' : x.latticeOver D.dualTorsion}
    (h : (u : V) - u' ∈ x.periodLattice) : x.bicharacter u = x.bicharacter u' := by
  ext t
  -- `E_B (a_t, β₁ u) = E_B (a_t, β₁ u') + E_B (a_t, β₁ (u - u'))`, an integer
  have hsplit : x.form.riemannForm (x.liftPoint t)
      (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u) =
      x.form.riemannForm (x.liftPoint t) (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) u') +
        x.form.riemannForm (x.liftPoint t)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) ((u : V) - u')) := by
    rw [map_sub, map_sub]
    ring
  rw [bicharacter_apply, bicharacter_apply, hsplit, mul_add, Circle.exp_add,
    x.form.circleExp_riemannForm_eq_one_of_mem_dualSubmodule
      (x.latticeOver_le_dualSubmodule_periodLattice le_rfl (x.liftPoint_mem_dualTorsion t))
      (x.scalarAction_mem_periodLattice D.rescaledBeta h), mul_one]

/-- $`c_0` is the trivial character. -/
@[simp]
theorem bicharacter_zero : x.bicharacter 0 = 1 := by
  ext t
  simp [bicharacter_apply]

/-- $`c_{u + v} = c_u c_v`. -/
theorem bicharacter_add (u v : x.latticeOver D.dualTorsion) :
    x.bicharacter (u + v) = x.bicharacter u * x.bicharacter v := by
  ext t
  simp only [bicharacter_apply, _root_.mul_apply, Submodule.coe_add, map_add, mul_add,
    Circle.exp_add]

/-! ### Theta coordinates -/

/-- The *theta coordinate* $`\theta_t = N_{a_t} \vartheta` at $`t \in T` of a function {lean}`ϑ`:
the normalised translate of {lean}`ϑ` for $`(B, \chi_D)` and $`\beta_1` by the point $`a_t` over
{lean}`t`. -/
def thetaCoord (ϑ : V → ℂ) (t : D.dualTorsion) : V → ℂ :=
  (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
    (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.liftPoint t) ϑ

/-- The defining formula of {name}`TauCeti.PolarizedPeriodMap.thetaCoord`. -/
theorem thetaCoord_def (ϑ : V → ℂ) (t : D.dualTorsion) :
    x.thetaCoord ϑ t =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.liftPoint t) ϑ :=
  -- the definition of `thetaCoord`
  (rfl)

/-- The theta coordinates are linear in {lean}`ϑ`: $`\theta_t(c \vartheta) = c \theta_t(\vartheta)`.
-/
@[simp]
theorem thetaCoord_smul (c : ℂ) (ϑ : V → ℂ) (t : D.dualTorsion) :
    x.thetaCoord (c • ϑ) t = c • x.thetaCoord ϑ t := by
  simp only [thetaCoord_def, map_smul]

variable {x} {ϑ : V → ℂ}

/-- *Independence of the representative*: if {lean}`ϑ` is a theta function of $`(B, \chi_D)` for
$`\Lambda_0`, then $`\theta_t = N_{Q y} \vartheta` for every $`y \in E^n` with $`[y]_g = t`. -/
theorem thetaCoord_eq_normalizedTranslate
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {t : D.dualTorsion} (hy : g.torsionClass y = t) :
    x.thetaCoord ϑ t =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.periodPoint y) ϑ := by
  -- `Q y - a_t ∈ Λ_0` and `β₁ a_t ∈ Λ_T` is dual to `Λ_0`
  rw [thetaCoord_def]
  refine (AppellHumbertData.normalizedTranslate_eq_of_sub_mem
    (riemannForm_appellHumbertData_scalarAction_rescaledBeta_add_eq_self _) ?_
    (x.periodPoint_sub_liftPoint_mem_periodLattice hy)
    (((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
      ⟨_, x.periodPoint_sub_liftPoint_mem_periodLattice hy⟩)).symm
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice]
  exact x.scalarAction_rescaledBeta_mem_latticeOver le_rfl (x.liftPoint_mem_dualTorsion t)

/-- If {lean}`ϑ` is a theta function of $`(B, \chi_D)` for $`\Lambda_0`, then
$`\theta_0 = \vartheta`, as $`a_0 \in \Lambda_0`. -/
@[simp]
theorem thetaCoord_zero
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace) :
    x.thetaCoord ϑ 0 = ϑ := by
  rw [thetaCoord_def]
  exact ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
    ⟨_, x.liftPoint_mem_latticeOver.mpr (zero_mem _)⟩

/-- *Theta coordinates are theta functions*: if {lean}`ϑ` is a theta function of $`(B, \chi_D)` for
$`\Lambda_0`, so is $`\theta_t`, as $`a_t \in \Lambda_T` lies in the dual of $`\Lambda_0`. -/
theorem thetaCoord_mem_thetaSpace
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (t : D.dualTorsion) :
    x.thetaCoord ϑ t ∈
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace := by
  rw [thetaCoord_def, AppellHumbertData.normalizedTranslate_apply]
  refine Submodule.smul_mem _ _
    (AppellHumbertData.twistedTranslate_mem_thetaSpace_of_mem_dualSubmodule ?_ hϑ)
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice]
  exact x.liftPoint_mem_dualTorsion t

/-- *Twisted theta coordinates.* For $`S \subseteq \Lambda`, if {lean}`ϑ` is a theta function of
$`(B, \chi_D)` for $`\Lambda_S`, then $`\theta_t` is a theta function for $`\Lambda_S` twisted by
$`l \mapsto \exp(2\pi i E_B(a_t, l))`. -/
theorem thetaCoord_mem_thetaSpace_add_ofAddChar {S : AddSubgroup (n → AdeleQuotient (𝓞 E) E)}
    (hS : S ≤ D.lagrangian)
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver S) (x.latticeOver_mono hS)).thetaSpace)
    (t : D.dualTorsion) :
    x.thetaCoord ϑ t ∈ (x.appellHumbertData (x.latticeOver S) (x.latticeOver_mono hS) +
      AppellHumbertData.ofAddChar ((x.appellHumbertData (x.latticeOver S)
        (x.latticeOver_mono hS)).riemannChar (x.liftPoint t))).thetaSpace := by
  rw [thetaCoord_def, normalizedTranslate_appellHumbertData_of_le (x.latticeOver_mono hS)
    (x.latticeOver_mono bot_le), AppellHumbertData.normalizedTranslate_apply]
  exact Submodule.smul_mem _ _ (AppellHumbertData.twistedTranslate_mem_thetaSpace hϑ _)

/-- The theta coordinates of a nonzero function are nonzero, as normalised translations are
injective. -/
theorem thetaCoord_ne_zero (hϑ : ϑ ≠ 0) (t : D.dualTorsion) : x.thetaCoord ϑ t ≠ 0 :=
  fun h ↦ hϑ (AppellHumbertData.normalizedTranslate_injective _ _ (h.trans (map_zero _).symm))

/-- *The theta coordinates span*: if $`\vartheta \ne 0` is a theta function of $`(B, \chi_D)` for
$`\Lambda_0`, the $`\theta_t`, $`t \in T`, span the theta functions of $`(B, \chi_D)` for
$`\Lambda_0` over $`\mathbb{C}`. -/
theorem span_thetaCoord_eq_thetaSpace
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    (hϑ0 : ϑ ≠ 0) :
    Submodule.span ℂ (Set.range (x.thetaCoord ϑ)) =
      (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver bot_le
  have := x.isZLattice_latticeOver bot_le
  refine le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr
    (thetaCoord_mem_thetaSpace hϑ))) ((x.isPositive_appellHumbertData
      (x.latticeOver_mono bot_le)).thetaSpace_le_of_twistedTranslate_mem hϑ hϑ0 _ fun a ha ↦ ?_)
  -- by irreducibility it suffices that the translate of `ϑ` by `a = Q y ∈ Λ_T` is a multiple of
  -- `θ_{[y]_g} = N_a ϑ`
  rw [riemannForm_appellHumbertData, x.dualSubmodule_periodLattice] at ha
  obtain ⟨y, hy, rfl⟩ := mem_latticeOver.mp ha
  have h := thetaCoord_eq_normalizedTranslate hϑ (t := ⟨_, hy⟩) rfl
  rw [AppellHumbertData.normalizedTranslate_apply, riemannForm_appellHumbertData] at h
  rw [eq_inv_smul_iff₀ (Circle.coe_ne_zero _)] at h
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- If {lean}`ϑ` is a theta function of $`(B, \chi_D)` for $`\Lambda_{\Lambda}`, then
$`\theta_s = \vartheta` for $`s \in \Lambda`, as $`a_s \in \Lambda_{\Lambda}`; in particular
$`\theta_s = \theta_0`. -/
theorem thetaCoord_eq_self_of_mem_lagrangian
    (hϑ : ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace)
    {s : D.dualTorsion} (hs : (s : n → AdeleQuotient (𝓞 E) E) ∈ D.lagrangian) :
    x.thetaCoord ϑ s = ϑ := by
  rw [thetaCoord_def, ← x.restrict_appellHumbertData le_rfl (x.latticeOver_mono bot_le),
    AppellHumbertData.normalizedTranslate_restrict]
  exact ((mem_thetaSpace_appellHumbertData_iff _).mp hϑ).2
    ⟨_, x.liftPoint_mem_latticeOver.mpr hs⟩

/-- *The theta law for normalised translations.* Let {lean}`ϑ` be a theta function of $`(B, \chi_D)`
for $`\Lambda_0`, $`y \in E^n` with $`[y]_g = s \in T` and $`u = Q y`. Then
$`N_u \theta_t = c_u (t) \theta_{s + t}`. -/
theorem normalizedTranslate_thetaCoord
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (t : D.dualTorsion) :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).normalizedTranslate
        (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta)) (x.periodPoint y)
        (x.thetaCoord ϑ t) =
      (x.bicharacter ⟨x.periodPoint y, by simp [hy]⟩ t : ℂ) •
        x.thetaCoord ϑ (s + t) := by
  -- `Q y + a_t = Q (y + z)` for `a_t = Q z`, and `y + z` represents `s + t`
  obtain ⟨z, hz, hza⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_def, bicharacter_apply, AppellHumbertData.normalizedTranslate_normalizedTranslate
    (riemannForm_appellHumbertData_scalarAction_rescaledBeta_add_eq_self _),
    riemannForm_appellHumbertData, ← hza, ← map_add,
    ← thetaCoord_eq_normalizedTranslate hϑ (t := s + t)
      (by rw [map_add, hy, hz, AddSubgroup.coe_add])]

/-- *The theta law.* Let {lean}`ϑ` be a theta function of $`(B, \chi_D)` for $`\Lambda_0`,
$`y \in E^n` with $`[y]_g = s \in T` and $`u = Q y`. Then the twisted translation by $`u` sends
$`\theta_t` to $`\exp(\pi i E_B(u, \beta_1 u)) c_u(t) \theta_{s + t}`. Both factors are roots of
unity ({name}`TauCeti.PolarizedPeriodMap.circleExp_pi_mul_riemannForm_pow_eq_one`,
{name}`TauCeti.PolarizedPeriodMap.bicharacter_apply_pow_natCard_eq_one`). -/
theorem twistedTranslate_thetaCoord
    (hϑ : ϑ ∈ (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).thetaSpace)
    {y : n → E} {s : D.dualTorsion} (hy : g.torsionClass y = s) (t : D.dualTorsion) :
    (x.appellHumbertData x.periodLattice (x.latticeOver_mono bot_le)).twistedTranslate
        (x.periodPoint y) (x.thetaCoord ϑ t) =
      ((Circle.exp (π * x.form.riemannForm (x.periodPoint y)
          (x.scalarAction (algebraMap (𝓞 E) E D.rescaledBeta) (x.periodPoint y))) : ℂ) *
        x.bicharacter ⟨x.periodPoint y, by simp [hy]⟩ t) •
        x.thetaCoord ϑ (s + t) := by
  have h := normalizedTranslate_thetaCoord hϑ hy t
  rw [AppellHumbertData.normalizedTranslate_apply, riemannForm_appellHumbertData] at h
  rw [mul_smul, ← h, smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero _), one_smul]

/-! ### Symmetry -/

variable (x) in
/-- *The theta coordinates under $`z \mapsto -z`.* There is a sign $`\varepsilon` such that the
theta coordinates of every theta function $`\vartheta` of $`(B, \chi_D)` for $`\Lambda_{\Lambda}`
satisfy $`\theta_t (-z) = \varepsilon \theta_{-t} (z)`. -/
theorem exists_sq_eq_one_and_forall_thetaCoord_apply_neg :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧
      ∀ ϑ ∈ (x.appellHumbertData (x.latticeOver D.lagrangian) le_rfl).thetaSpace,
        ∀ (t : D.dualTorsion) (z : V), x.thetaCoord ϑ t (-z) = ε * x.thetaCoord ϑ (-t) z := by
  have := x.finiteDimensional
  have := x.discreteTopology_latticeOver D.lagrangian_le_dualTorsion
  have := x.isZLattice_latticeOver D.lagrangian_le_dualTorsion
  -- the sign of the self-dual lattice `Λ_Λ`
  have hD := x.isPositive_appellHumbertData (le_refl (x.latticeOver D.lagrangian))
  obtain ⟨ε, hε, h⟩ := hD.exists_sq_eq_one_and_forall_normalizedTranslate_apply_neg
      (by rw [riemannForm_appellHumbertData, x.dualSubmodule_latticeOver_lagrangian])
      (x.semichar_appellHumbertData_apply_sq_eq_one le_rfl)
  refine ⟨ε, hε, fun ϑ hϑ t z ↦ ?_⟩
  -- `θ_t = N_{a_t} ϑ` and `θ_{-t} = N_{-a_t} ϑ`, with `a_t = Q y`, and `-y` represents `-t`
  obtain ⟨y, hy, hya⟩ := x.exists_periodPoint_eq_liftPoint t
  rw [thetaCoord_eq_normalizedTranslate
    (x.thetaSpace_appellHumbertData_le le_rfl (x.latticeOver_mono bot_le) hϑ) (y := -y)
    (t := -t) (by rw [map_neg, hy, AddSubgroup.coe_neg]), map_neg, hya, thetaCoord_def,
    x.normalizedTranslate_appellHumbertData_of_le le_rfl (x.latticeOver_mono bot_le),
    x.normalizedTranslate_appellHumbertData_of_le le_rfl (x.latticeOver_mono bot_le)]
  exact h ϑ hϑ _ _ z

end TauCeti.PolarizedPeriodMap
