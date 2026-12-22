/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Kaehler.Basic
public import TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation
public import TauCeti.RingTheory.Derivation.LogDeriv
public import TauCeti.RingTheory.KoszulComplex.ExteriorAlgebra

import TauCeti.RingTheory.Derivation.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Kähler differentials of a Laurent ring and the twisted de Rham complex of a torus

The variables $`x_i` of the Laurent ring $`L = R[x_i^{\pm1} : i \in K]`, the coordinate ring of the
split torus $`T = G_m^K`, are units, so they have logarithmic differentials
$`\operatorname{dlog} x_i = x_i^{-1}\, dx_i \in \Omega[L/R]` ({forward}`TauCeti.LaurentRing.dlog`).
A derivation $`\delta` of $`L` is determined by its values on the variables: on a monomial it is
$`\delta(x^m) = x^m \sum_i m_i x_i^{-1} \delta(x_i)`
({forward}`TauCeti.LaurentRing.derivation_single`), because the logarithmic derivative
$`u \mapsto u^{-1} \delta(u)` of units ({name}`Derivation.logDeriv`) is additive. For the universal
derivation this says $`d(x^m) = x^m \sum_i m_i \operatorname{dlog} x_i`, and the module of Kähler
differentials $`\Omega[L/R]` is free on the $`\operatorname{dlog} x_i`
({forward}`TauCeti.LaurentRing.dlogBasis`), the coordinates of $`d f` being the Euler derivatives
$`\theta_i f = x_i \partial f/\partial x_i`: $`d f = \sum_i \theta_i(f) \operatorname{dlog} x_i`
({forward}`TauCeti.LaurentRing.D_eq_sum_eulerDerivation_smul_dlog`). This is the polynomial-ring
statement
{name (scope := "Mathlib.RingTheory.Kaehler.Polynomial")}`KaehlerDifferential.mvPolynomialBasis`
with $`dx_i` replaced by $`\operatorname{dlog} x_i`.

Consequently, for finitely many variables, the exterior algebra of $`\Omega[L/R]` over $`L`, the
algebraic differential forms on $`T`, has the basis
$`\operatorname{dlog} x_J = \operatorname{dlog} x_{j_1} \wedge \cdots \wedge \operatorname{dlog} x_{j_q}`
($`j_1 < \cdots < j_q`), and the forms of degree $`q` are the families
$`\omega : \operatorname{Finset}(K) \to L` supported on index sets of cardinality $`q`
({name}`Module.Basis.sum_smul_exteriorAlgebra_mem_exteriorPower_iff`). In this basis the Koszul
differential of the twisted Euler operators $`\theta_i + \theta_i(\varphi)`, by which the twisted de
Rham complex is represented in {module}`TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation`, is
$`f \operatorname{dlog} x_J \mapsto (d f + f\, d\varphi) \wedge \operatorname{dlog} x_J`
({forward}`TauCeti.LaurentRing.sum_koszulCochainDifferential_twistedEuler_smul_dlog`). The forms
$`\operatorname{dlog} x_J` are closed, so this is the differential $`d + d\varphi \wedge` of the
algebraic de Rham complex $`(\Omega^\bullet(T), d + d\varphi \wedge)` of the exponential connection
$`E^{\varphi}`: the Koszul complex of the twisted Euler operators is that complex, written in the
basis $`\operatorname{dlog} x_J`, and its cohomology is the twisted de Rham cohomology
$`H^\bullet_{dR}(T, E^{\varphi})`.

## Main definitions

* {forward}`TauCeti.LaurentRing.dlog` $`i`: the logarithmic differential
  $`\operatorname{dlog} x_i = x_i^{-1}\, dx_i`.
* {forward}`TauCeti.LaurentRing.dlogBasis` $`R` $`K`: the basis $`(\operatorname{dlog} x_i)_i` of
  $`\Omega[L/R]`.

## Main results

* {forward}`TauCeti.LaurentRing.derivation_single`: a derivation on a monomial $`x^m`.
* {forward}`TauCeti.LaurentRing.derivation_ext`: derivations of a Laurent ring agreeing on the
  variables are equal.
* {forward}`TauCeti.LaurentRing.dlogBasis_repr_D`: the coordinates of $`d f` in the basis
  $`\operatorname{dlog} x_i` are the Euler derivatives $`\theta_i f`.
* {forward}`TauCeti.LaurentRing.D_eq_sum_eulerDerivation_smul_dlog`:
  $`d f = \sum_i \theta_i(f) \operatorname{dlog} x_i`.
* {forward}`TauCeti.LaurentRing.sum_koszulCochainDifferential_twistedEuler_smul_dlog`: in the basis
  $`\operatorname{dlog} x_J`, the Koszul differential of the twisted Euler operators is
  $`d + d\varphi \wedge`.

## References

* A. Adolphson and S. Sperber, _On twisted de Rham cohomology_, Nagoya Math. J. 146 (1997),
  for the twisted de Rham complex of a torus in the basis $`\operatorname{dlog} x_J`.
* J.-D. Yu, _Irregular Hodge filtration on twisted de Rham cohomology_, Manuscripta Math. 144
  (2014), §4.
-/

public section

open AddMonoidAlgebra KaehlerDifferential

namespace TauCeti.LaurentRing

variable {R K : Type*}

/-! ### Derivations of a Laurent ring -/

section Derivation

variable [CommSemiring R] {M : Type*} [AddCommGroup M] [Module (LaurentRing R K) M] [Module R M]
  [IsScalarTower R (LaurentRing R K) M]

/-- *A derivation on a monomial.* For a derivation {lean}`δ` of the Laurent ring,
$`\delta(r x^m) = r x^m \sum_i m_i x_i^{-1} \delta(x_i)`. -/
theorem derivation_single (δ : Derivation R (LaurentRing R K) M) (m : K →₀ ℤ) (r : R) :
    δ (single m r) =
      single m r • m.sum fun i k ↦
        k • ((((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • δ (X i)) := by
  -- The monomial is `r` times the unit `u = ∏_i x_i^{m_i}`, and the logarithmic derivative
  -- `u⁻¹ δ(u)` is additive in `u`.
  set u : (LaurentRing R K)ˣ := m.prod fun i n ↦ unitX i ^ n
  have hu : δ.logDeriv (.ofMul u) =
      m.sum fun i k ↦ k • ((((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • δ (X i)) := by
    simp [u, Finsupp.prod, Finsupp.sum, ofMul_prod, ofMul_zpow]
  rw [← hu, single_eq_smul_prod, δ.map_smul, ← δ.val_smul_logDeriv, smul_assoc]

/-- *Derivations of a Laurent ring are determined by their values on the variables.* -/
@[ext]
theorem derivation_ext {δ₁ δ₂ : Derivation R (LaurentRing R K) M}
    (h : ∀ i, δ₁ (X i) = δ₂ (X i)) : δ₁ = δ₂ := by
  refine Derivation.ext fun f ↦ ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single m r => simp [derivation_single, h]

end Derivation

/-! ### The basis of logarithmic differentials -/

variable [CommRing R]

/-- The *logarithmic differential* $`\operatorname{dlog} x_i = x_i^{-1}\, dx_i` of the variable
$`x_i`, a Kähler differential of the Laurent ring: the logarithmic derivative
{name}`Derivation.logDeriv` of the universal derivation at the unit $`x_i`. The
$`\operatorname{dlog} x_i` form a basis of the Kähler differentials
({forward}`TauCeti.LaurentRing.dlogBasis`). -/
noncomputable def dlog (i : K) : Ω[LaurentRing R K⁄R] :=
  (D R (LaurentRing R K)).logDeriv (.ofMul (unitX i))

/-- $`\operatorname{dlog} x_i` is the logarithmic derivative of the universal derivation at the unit
$`x_i`. -/
theorem dlog_eq_logDeriv (i : K) :
    (dlog i : Ω[LaurentRing R K⁄R]) = (D R (LaurentRing R K)).logDeriv (.ofMul (unitX i)) :=
  (rfl)

/-- The defining equation $`\operatorname{dlog} x_i = x_i^{-1}\, dx_i`. -/
theorem dlog_def (i : K) : (dlog i : Ω[LaurentRing R K⁄R]) =
    (((unitX i)⁻¹ : (LaurentRing R K)ˣ) : LaurentRing R K) • D R (LaurentRing R K) (X i) := by
  rw [dlog_eq_logDeriv, Derivation.logDeriv_apply, val_unitX]

/-- $`x_i \operatorname{dlog} x_i = dx_i`. -/
@[simp]
theorem X_smul_dlog (i : K) : (X i : LaurentRing R K) • (dlog i : Ω[LaurentRing R K⁄R]) =
    D R (LaurentRing R K) (X i) := by
  rw [dlog_eq_logDeriv, ← val_unitX, Derivation.val_smul_logDeriv]

/-- *The differential of a monomial*: $`d(r x^m) = r x^m \sum_i m_i \operatorname{dlog} x_i`. -/
theorem D_single (m : K →₀ ℤ) (r : R) :
    D R (LaurentRing R K) (single m r) = single m r • m.sum fun i k ↦ k • dlog i := by
  simp only [derivation_single, dlog_def]

private theorem liftKaehlerDifferential_pi_eulerDerivation_dlog [DecidableEq K] (i : K) :
    (Derivation.pi (eulerDerivation (R := R) (K := K))).liftKaehlerDifferential (dlog i) =
      Pi.single i 1 := by
  refine funext fun j ↦ ?_
  rw [dlog_def, map_smul, Derivation.liftKaehlerDifferential_comp_D, Pi.smul_apply,
    Derivation.pi_apply]
  rcases eq_or_ne j i with rfl | hji
  · rw [eulerDerivation_X_self, Pi.single_eq_same, smul_eq_mul, ← val_unitX, Units.inv_mul]
  · rw [eulerDerivation_X_of_ne hji, Pi.single_eq_of_ne hji, smul_zero]

private theorem linearIndependent_dlog :
    LinearIndependent (LaurentRing R K) (dlog : K → Ω[LaurentRing R K⁄R]) := by
  classical
  refine LinearIndependent.of_comp
    (Derivation.pi (eulerDerivation (R := R) (K := K))).liftKaehlerDifferential ?_
  convert Pi.linearIndependent_single_one K (LaurentRing R K) using 1
  exact funext fun i ↦ liftKaehlerDifferential_pi_eulerDerivation_dlog i

private theorem top_le_span_range_dlog :
    ⊤ ≤ Submodule.span (LaurentRing R K) (Set.range (dlog : K → Ω[LaurentRing R K⁄R])) := by
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single m r =>
    rw [D_single]
    exact Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun i _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _)

variable (R K) in
/-- *The Kähler differentials of a Laurent ring are free on the logarithmic differentials*:
$`(\operatorname{dlog} x_i)_i` is a basis of $`\Omega[L/R]` over $`L = R[x_i^{\pm1} : i \in K]`. -/
noncomputable def dlogBasis : Module.Basis K (LaurentRing R K) Ω[LaurentRing R K⁄R] :=
  .mk linearIndependent_dlog top_le_span_range_dlog

@[simp]
theorem dlogBasis_apply (i : K) : dlogBasis R K i = dlog i :=
  Module.Basis.mk_apply _ _ _

/-- *The coordinates of $`d f` in the basis $`\operatorname{dlog} x_i` are the Euler derivatives*
$`\theta_i f`. -/
@[simp]
theorem dlogBasis_repr_D (f : LaurentRing R K) (i : K) :
    (dlogBasis R K).repr (D R (LaurentRing R K) f) i = eulerDerivation i f := by
  classical
  have h : (Finsupp.lcoeFun ∘ₗ ((dlogBasis R K).repr : Ω[LaurentRing R K⁄R] →ₗ[_] _)) =
      (Derivation.pi (eulerDerivation (R := R) (K := K))).liftKaehlerDifferential := by
    refine (dlogBasis R K).ext fun j ↦ ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, dlogBasis_apply,
      liftKaehlerDifferential_pi_eulerDerivation_dlog, Finsupp.lcoeFun_apply,
      Finsupp.coe_single]
  have := congr($h (D R (LaurentRing R K) f) i)
  rwa [Derivation.liftKaehlerDifferential_comp_D, Derivation.pi_apply] at this

/-- *The differential of a Laurent polynomial in the basis $`\operatorname{dlog} x_i`*:
$`d f = \sum_i \theta_i(f) \operatorname{dlog} x_i`, where $`\theta_i = x_i \partial/\partial x_i`
is the Euler derivation. -/
theorem D_eq_sum_eulerDerivation_smul_dlog [Fintype K] (f : LaurentRing R K) :
    D R (LaurentRing R K) f = ∑ i, eulerDerivation i f • dlog i := by
  conv_lhs => rw [← (dlogBasis R K).sum_repr (D R (LaurentRing R K) f)]
  simp

/-! ### The twisted de Rham complex of the torus -/

/-- *The Koszul complex of the twisted Euler operators is the twisted de Rham complex.* Write the
differential forms on the torus in the basis $`\operatorname{dlog} x_J` of the exterior algebra of
$`\Omega[L/R]`. The Koszul differential of the twisted Euler operators
$`\theta_i + \theta_i(\varphi)` sends the form $`\sum_J \omega_J \operatorname{dlog} x_J` to
$`\sum_J (d \omega_J + \omega_J\, d\varphi) \wedge \operatorname{dlog} x_J`: since the
$`\operatorname{dlog} x_J` are closed, this is the differential $`d + d\varphi \wedge` of the
algebraic de Rham complex of the exponential connection $`E^{\varphi}`. -/
theorem sum_koszulCochainDifferential_twistedEuler_smul_dlog [Fintype K] [LinearOrder K]
    (φ : LaurentRing R K) (ω : Finset K → LaurentRing R K) :
    ∑ J, koszulCochainDifferential (twistedEuler φ) ω J • (dlogBasis R K).ExteriorAlgebra J =
      ∑ J, ExteriorAlgebra.ι (LaurentRing R K)
          (D R (LaurentRing R K) (ω J) + ω J • D R (LaurentRing R K) φ) *
        (dlogBasis R K).ExteriorAlgebra J := by
  rw [Module.Basis.sum_koszulCochainDifferential_smul_exteriorAlgebra]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp only [twistedEuler_apply, dlogBasis_apply, D_eq_sum_eulerDerivation_smul_dlog, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm (ω J)]

end TauCeti.LaurentRing
