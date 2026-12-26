/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Map
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
public import TauCeti.RingTheory.PowerSeries.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The joint Taylor map

Let $`R[q]^{>0}`, the completion {name}`TauCeti.CycloCompletion` of $`R` at $`\{n \mid 0 < n\}` be
Habiro's cyclotomic completion at all positive orders. For $`m \ge 1` let $`A_m(R) = R[q]/(\Phi_m)`
be the universal cyclotomic algebra, whose universal root $`z_m` is the class of $`q`. The joint
Taylor map {forward}`TauCeti.CycloCompletion.iota` $`R`, an $`R`-algebra homomorphism from
$`R[q]^{>0}` to {name}`TauCeti.TaylorProduct` $`R`, expands an element at every $`z_m` at once, in
the variable $`u` with $`q = z_m (1 - u)`. On a polynomial $`g` it is
$`\iota(g)_m = g(z_m (1 - u))`.

It is built from the additive Taylor expansion {name}`TauCeti.CycloCompletion.taylorAt` at $`z_m`,
in the variable $`X = q - z_m`, by the change of variable $`X = -z_m u` without constant term,
Mathlib's {name}`PowerSeries.rescale` applied to $`-z_m`. So the coefficient of $`u^k` is
$`(-z_m)^k` times the coefficient of $`X^k`. On a polynomial it is $`(-z_m)^k D_k g(z_m)`, where
$`D_k` is the $`k`th Hasse derivative. The two expansions differ by a sign in every odd degree. At
order one, where $`z_1 = 1`, the expansion of $`q` is $`1 - u`, while its additive expansion is
$`1 + X`.

A coefficient of $`\iota(x)` of weight $`m (k + 1) \le N` depends only on the class of $`x` modulo
the factorial polynomial $`P_N`, since $`\Phi_m^{k + 1}` divides $`P_N`. It is the coefficient of
$`\iota(g)` for any polynomial $`g` representing $`x` modulo $`P_N`. The map is natural in the
coefficient ring. Every coefficient is locally constant, so $`\iota` is continuous for the product
topology on the coefficients, whatever the topologies on the $`A_m(R)`.

## Main definitions

* {forward}`TauCeti.CycloCompletion.iota` $`R`: the joint Taylor map
  $`R[q]^{>0} \to {}` {name}`TauCeti.TaylorProduct` $`R`, an $`R`-algebra homomorphism.

## Main results

* {forward}`TauCeti.CycloCompletion.iota_apply`: the order-$`m` component is the additive Taylor
  expansion at $`z_m` after the change of variable $`X = -z_m u`.
* {forward}`TauCeti.CycloCompletion.coeff_iota_of_proj_eq_mk`: the coefficient of $`u^k` in order
  $`m` is $`(-z_m)^k D_k g(z_m)` for every polynomial $`g` representing the element modulo a
  multiple of $`\Phi_m^{k + 1}`.
* {forward}`TauCeti.CycloCompletion.iota_fromPoly`,
  {forward}`TauCeti.CycloCompletion.iota_fromPoly_X`,
  {forward}`TauCeti.CycloCompletion.coeff_iota_fromPoly`: on polynomials
  $`\iota(g)_m = g(z_m (1 - u))`, so $`\iota(q)_m = z_m - z_m u`, with coefficients
  $`(-z_m)^k D_k g(z_m)`.
* {forward}`TauCeti.CycloCompletion.coord_iota_fromPoly`: the reduced coordinates of $`\iota(g)` are
  the coefficients of the remainders of the $`(-q)^k D_k g` modulo the $`\Phi_m`.
* {forward}`TauCeti.CycloCompletion.coord_iota_fromPoly_of_cyclotomic_eq`: if $`\Phi_m = q - a`,
  they are the values $`(-a)^k D_k g(a)`.
* {forward}`TauCeti.CycloCompletion.coeff_iota_of_proj_factorialIndex_eq_mk`: compatibility with the
  factorial projections.
* {forward}`TauCeti.CycloCompletion.iota_map`: naturality in the coefficient ring.
* {forward}`TauCeti.CycloCompletion.continuous_iota`: continuity for the product topology on the
  coefficients.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, _The Habiro ring of a number field_,
  arXiv:2412.04241v2, §5.1, (298), p. 59.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit

variable (R : Type*) [CommRing R]

/-- The joint Taylor map $`\iota : R[q]^{>0} \to` {lean}`TaylorProduct R`. Its order-$`m` component
expands an element at the universal root $`z_m` of $`A_m(R) = R[q]/(\Phi_m)` in the variable $`u`
with $`q = z_m (1 - u)`: it is the additive Taylor expansion {name}`taylorAt` at $`z_m`, in
$`X = q - z_m`, followed by the change of variable $`X = -z_m u`. -/
noncomputable def iota : CycloCompletion R {n | 0 < n} →ₐ[R] TaylorProduct R :=
  AlgHom.pi fun m ↦
    ((PowerSeries.rescaleAlgHom (-AdjoinRoot.root (cyclotomic (m : ℕ) R))).restrictScalars R).comp
      (taylorAt m.pos (AdjoinRoot.root _) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]))

variable {R}

/-- The order-{lean}`m` component of $`\iota(x)` is the additive Taylor expansion of {lean}`x` at
$`z_m` after the change of variable $`X = -z_m u`. -/
theorem iota_apply (x : CycloCompletion R {n | 0 < n}) (m : ℕ+) :
    iota R x m = PowerSeries.rescale (-AdjoinRoot.root (cyclotomic (m : ℕ) R))
      (taylorAt m.pos (AdjoinRoot.root _) (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) x) := by
  simp [iota, ← PowerSeries.coe_rescaleAlgHom]

/-- The coefficient of $`u^k` in the order-{lean}`m` component of $`\iota(x)` is
$`(-z_m)^k D_k g(z_m)` for any polynomial {lean}`g` representing {lean}`x` modulo an index divisible
by $`\Phi_m^{k + 1}`. -/
theorem coeff_iota_of_proj_eq_mk {m : ℕ+} {k : ℕ} {f : cycloIndex R {n | 0 < n}}
    (hf : cyclotomic (m : ℕ) R ^ (k + 1) ∣ (f : R[X])) {x : CycloCompletion R {n | 0 < n}}
    {g : R[X]} (hg : proj f x = AdjoinRoot.mk (f : R[X]) g) :
    PowerSeries.coeff k (iota R x m) = (-AdjoinRoot.root (cyclotomic (m : ℕ) R)) ^ k *
      AdjoinRoot.mk (cyclotomic (m : ℕ) R) (hasseDeriv k g) := by
  rw [iota_apply, PowerSeries.coeff_rescale, coeff_taylorAt_of_proj_eq_mk m.pos _ _ hf hg,
    AdjoinRoot.aeval_eq]

/-- *Values on polynomials.* On a polynomial {lean}`g`, the order-{lean}`m` component of $`\iota(g)`
is $`g(z_m (1 - u))`. -/
@[simp]
theorem iota_fromPoly (g : R[X]) (m : ℕ+) :
    iota R (fromPoly R _ g) m =
      aeval (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) g := by
  have h : (Pi.evalAlgHom R _ m).comp ((iota R).comp (fromPoly R {n | 0 < n})) =
      aeval (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) := by
    refine Polynomial.algHom_ext ?_
    -- The change of variable fixes the constant `z_m`, by main's `PowerSeries.rescale_C`.
    simp [iota_apply, PowerSeries.rescale_X]
    ring
  exact AlgHom.congr_fun h g

/-- The order-{lean}`m` component of $`\iota(q)` is $`z_m (1 - u) = z_m - z_m u`. -/
theorem iota_fromPoly_X (m : ℕ+) :
    iota R (fromPoly R _ X) m =
      PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X) := by
  rw [iota_fromPoly, aeval_X]

/-- On a polynomial {lean}`g`, the coefficient of $`u^k` in the order-{lean}`m` component of
$`\iota(g)` is $`(-z_m)^k D_k g(z_m)`. -/
theorem coeff_iota_fromPoly (g : R[X]) (m : ℕ+) (k : ℕ) :
    PowerSeries.coeff k (iota R (fromPoly R _ g) m) =
      (-AdjoinRoot.root (cyclotomic (m : ℕ) R)) ^ k *
        AdjoinRoot.mk (cyclotomic (m : ℕ) R) (hasseDeriv k g) :=
  coeff_iota_of_proj_eq_mk (f := ⟨_, cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩) dvd_rfl
    (proj_fromPoly _ g)

/-- On a polynomial {lean}`g`, the reduced coordinates of the coefficient of $`u^k` in the
order-{lean}`m` component of $`\iota(g)` are the coefficients of the remainder of $`(-q)^k D_k g`
modulo $`\Phi_m`. -/
theorem coord_iota_fromPoly (g : R[X]) (m : ℕ+) (k j : ℕ) :
    TaylorProduct.coord m k j (iota R (fromPoly R _ g)) =
      (((-X) ^ k * hasseDeriv k g) %ₘ cyclotomic (m : ℕ) R).coeff j :=
  TaylorProduct.coord_eq_coeff_modByMonic (by rw [coeff_iota_fromPoly]; simp) j

/-- If $`\Phi_m = q - a` over {lean}`R`, the constant reduced coordinate of the coefficient of
$`u^k` in the order-{lean}`m` component of $`\iota(g)` is $`(-a)^k D_k g(a)`. -/
theorem coord_iota_fromPoly_of_cyclotomic_eq {m : ℕ+} {a : R}
    (hm : cyclotomic (m : ℕ) R = X - C a) (g : R[X]) (k : ℕ) :
    TaylorProduct.coord m k 0 (iota R (fromPoly R _ g)) = (-a) ^ k * (hasseDeriv k g).eval a := by
  rw [coord_iota_fromPoly, hm, modByMonic_X_sub_C_eq_C_eval, coeff_C_zero, eval_mul, eval_pow,
    eval_neg, eval_X]

/-- *Compatibility with the factorial projections.* If {lean}`g` represents {lean}`x` modulo $`P_N`,
the coefficients of $`\iota(x)` and $`\iota(g)` of weight $`m (k + 1) \le N` agree. -/
theorem coeff_iota_of_proj_factorialIndex_eq_mk {x : CycloCompletion R {n | 0 < n}} {N : ℕ}
    {g : R[X]} (hg : proj (factorialIndex R N) x = AdjoinRoot.mk _ g) {m : ℕ+} {k : ℕ}
    (hk : (m : ℕ) * (k + 1) ≤ N) :
    PowerSeries.coeff k (iota R x m) = PowerSeries.coeff k (iota R (fromPoly R _ g) m) := by
  rw [coeff_iota_fromPoly, coeff_iota_of_proj_eq_mk ?_ hg]
  rw [coe_factorialIndex]
  exact (cyclotomic_pow_dvd_factorialPoly hk).mul_left _

/-- *Coefficient naturality.* For a ring homomorphism {lean}`φ : R →+* R'`, the joint Taylor map
over {lean}`R'` of the coefficient change of {lean}`x` is the coefficient change of the joint Taylor
map of {lean}`x` over {lean}`R`. -/
theorem iota_map {R' : Type*} [CommRing R'] (φ : R →+* R') (x : CycloCompletion R {n | 0 < n}) :
    iota R' (CycloCompletion.map φ {n | 0 < n} x) = TaylorProduct.map φ (iota R x) := by
  funext m
  ext k
  obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective (proj (⟨cyclotomic (m : ℕ) R ^ (k + 1),
    cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩ : cycloIndex R {n | 0 < n}) x)
  have hg' : proj (⟨cyclotomic (m : ℕ) R' ^ (k + 1),
      cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩ : cycloIndex R' {n | 0 < n})
      (CycloCompletion.map φ {n | 0 < n} x) = AdjoinRoot.mk _ (g.map φ) := by
    rw [proj_map φ (f := ⟨_, cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩)
      (f' := ⟨_, cyclotomic_pow_mem_cycloIndex m.pos (k + 1)⟩)
      (by rw [Polynomial.map_pow, map_cyclotomic]), ← hg, AdjoinRoot.map_mk]
  -- `by exact` postpones `dvd_rfl` until the index is known from the representative.
  rw [TaylorProduct.map_apply, PowerSeries.coeff_map,
    coeff_iota_of_proj_eq_mk (by exact dvd_rfl) hg', coeff_iota_of_proj_eq_mk (by exact dvd_rfl)
      hg.symm]
  simp [hasseDeriv_map]

open scoped PowerSeries.WithPiTopology in
/-- The joint Taylor map is continuous for the product topology on the coefficients, whatever the
topologies on the $`A_m(R)`. -/
@[fun_prop, continuity]
theorem continuous_iota [∀ m : ℕ+, TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) R))] :
    Continuous (iota R) := by
  refine continuous_pi fun m ↦ continuous_iff_continuousAt.2 fun x ↦
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).2 fun k ↦ ?_
  simp only [iota_apply, PowerSeries.coeff_rescale]
  exact ((isLocallyConstant_coeff_taylorAt _ _ _ k).comp _).continuous.tendsto x

end TauCeti.CycloCompletion
