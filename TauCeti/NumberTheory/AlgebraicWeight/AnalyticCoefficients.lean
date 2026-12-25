/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.AlgebraicWeight.CoefficientModule
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.WeightCharacter
import scripts.DocRoles

set_option doc.verso true

/-!
# The algebraic coefficient modules inside the unit Tate algebra

Let $`R` be a complete ultrametric normed commutative ring with $`\|1\| = 1` and
$`n \colon \operatorname{Fin}(k) \to \mathbb{N}`. The algebraic coefficient module $`L_n(R)`
({name}`TauCeti.algWeightModule`), the polynomials of degree at most $`n(i)` in each $`z_i`, lies in
the unit Tate algebra $`R\langle z_1, \ldots, z_k\rangle`, and the inclusion
{forward}`TauCeti.algWeightToRestricted` is injective.

A tuple of matrices $`\gamma_i = \begin{pmatrix} a_i & b_i \\ c_i & d_i \end{pmatrix}` with
$`\|a_i\|, \|b_i\| \le 1`, $`\|c_i\| < 1` and $`d_i` a multiplicative unit of norm one
({name}`TauCeti.MvPowerSeries.moebiusSubmonoid`) acts on $`R\langle z\rangle` by the weight-$`n`
Möbius slash $`f \mapsto \prod_i (c_i z_i + d_i)^{n_i} \cdot f((a z + b) / (c z + d))` of
{name}`TauCeti.MvPowerSeries.moebiusAutomorphyFactor`, and on $`L_n(R)` by the untwisted algebraic
slash {name}`TauCeti.algWeightMatrixRep`. The inclusion intertwines the two
({forward}`TauCeti.algWeightToRestricted_algWeightMatrixRep`): on a monomial $`z^m` with $`m \le n`
both give $`\prod_i (a_i z_i + b_i)^{m_i} (c_i z_i + d_i)^{n_i - m_i}`, because the Möbius series
times its denominator is its numerator. So the algebraic slash is the restriction of the analytic
one to the polynomials of bounded degree, and the inclusion is an intertwining map of
representations of the monoid ({forward}`TauCeti.algWeightToRestrictedIntertwiningMap`). The
determinant twist is a scalar on both sides, so for invertible matrices the weight-$`(n, s)` slash
{name}`TauCeti.algWeightSlash` is the Möbius slash multiplied by $`\prod_i \det(\gamma_i)^{s_i}`
({forward}`TauCeti.algWeightToRestricted_algWeightSlash`).

For the monoid $`\Sigma_0(I)` acting through ring homomorphisms $`\sigma_i` (the embeddings of a
local field), the analytic weight $`u \mapsto \prod_i \sigma_i(u)^{n_i}`
({name}`TauCeti.MvPowerSeries.AnalyticWeight.algebraic`) has the weight-$`n` Möbius factor, so its
analytic slash restricts on $`L_n(R)` to the algebraic slash of the matrices $`\sigma_i(\gamma)`
({forward}`TauCeti.algWeightToRestricted_algWeightMatrixRep_mapMatrix`). This is how classical
coefficient modules, and through them classical forms, sit inside the analytic ones of $`p`-adic
families.

## Main definitions

* {forward}`TauCeti.algWeightToRestricted`: the inclusion $`L_n(R) \to R\langle z\rangle`.
* {forward}`TauCeti.algWeightToRestrictedIntertwiningMap`: the same map, intertwining the untwisted
  algebraic slash with the weight-$`n` Möbius slash.

## Main results

* {forward}`TauCeti.algWeightToRestricted_injective`: the inclusion is injective.
* {forward}`TauCeti.algWeightToRestricted_algWeightMatrixRep`: the inclusion intertwines the
  untwisted algebraic slash with the weight-$`n` Möbius slash.
* {forward}`TauCeti.algWeightToRestricted_algWeightSlash`: the weight-$`(n, s)` slash of invertible
  matrices is the Möbius slash scaled by $`\prod_i \det(\gamma_i)^{s_i}`.
* {forward}`TauCeti.algWeightToRestricted_algWeightMatrixRep_mapMatrix`: the analytic slash of the
  algebraic weight restricts to the algebraic slash.

## References

* K. Buzzard, _Eigenvarieties_, in _L-functions and Galois representations_, LMS Lecture Note
  Ser. 320, Cambridge University Press (2007), §§9–10.
* D. Jacobs, _Slopes of compact Hecke operators_, PhD thesis, Imperial College London (2003),
  §1.5.
-/

public section

open MvPolynomial MulOpposite TauCeti.MvPowerSeries TauCeti.Matrix
open _root_.MvPowerSeries (IsRestricted isRestricted_monomial)

namespace TauCeti

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] {k : ℕ}

section Inclusion

variable (R) in
/-- The inclusion of the algebraic coefficient module $`L_n(R)` into the unit Tate algebra
$`R\langle z_1, \ldots, z_k\rangle`: a polynomial is a restricted power series. -/
noncomputable def algWeightToRestricted (n : Fin k → ℕ) :
    algWeightModule R n →ₗ[R] IsRestricted.subring (R := R) fun _ : Fin k ↦ (1 : ℝ) :=
  (polynomialToRestricted _).toLinearMap ∘ₗ (algWeightModule R n).subtype

@[simp]
theorem algWeightToRestricted_apply {n : Fin k → ℕ} (P : algWeightModule R n) :
    algWeightToRestricted R n P = polynomialToRestricted _ (P : MvPolynomial (Fin k) R) :=
  (rfl)

/-- The underlying power series of the inclusion of $`P \in L_n(R)` is {lean}`P` itself. -/
theorem coe_algWeightToRestricted_apply {n : Fin k → ℕ} (P : algWeightModule R n) :
    (algWeightToRestricted R n P : _root_.MvPowerSeries (Fin k) R) = P := by
  rw [algWeightToRestricted_apply, coe_polynomialToRestricted]

/-- The inclusion of $`L_n(R)` into the unit Tate algebra is injective. -/
theorem algWeightToRestricted_injective (n : Fin k → ℕ) :
    Function.Injective (algWeightToRestricted R n) := fun P Q h ↦
  Subtype.ext <| MvPolynomial.coe_injective _ _ <| by
    simpa only [coe_algWeightToRestricted_apply] using congrArg Subtype.val h

end Inclusion

section Moebius

variable [CompleteSpace R] [NormOneClass R] {n : Fin k → ℕ}

/-- *The algebraic slash is the restriction of the Möbius slash.* For matrices
$`\gamma_i \in \operatorname{moebiusSubmonoid}(R)`, the inclusion of $`L_n(R)` into
$`R\langle z\rangle` carries the untwisted algebraic slash
$`P \mapsto \prod_i (c_i z_i + d_i)^{n_i} P((a z + b) / (c z + d))` to the weight-{lean}`n` Möbius
slash. -/
theorem algWeightToRestricted_algWeightMatrixRep (γ : Fin k → moebiusSubmonoid R)
    (P : algWeightModule R n) :
    algWeightToRestricted R n
        (algWeightMatrixRep R n (op fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) R)) P) =
      (moebiusAutomorphyFactor R n).slash (op γ) (algWeightToRestricted R n P) := by
  suffices h : algWeightToRestricted R n ∘ₗ
      algWeightMatrixRep R n (op fun i ↦ (γ i : Matrix (Fin 2) (Fin 2) R)) =
      ((moebiusAutomorphyFactor R n).slash (op γ)).toLinearMap ∘ₗ algWeightToRestricted R n from
    LinearMap.congr_fun h P
  refine (basisRestrictSupport R _).ext fun m ↦ ?_
  have hm : ∀ i, (m : Fin k →₀ ℕ) i ≤ n i := m.property
  -- both sides of the monomial `z^m` are products over the variables
  simp only [LinearMap.comp_apply, basisRestrictSupport_apply, algWeightToRestricted_apply,
    coe_algWeightMatrixRep_monomial _ hm, ContinuousLinearMap.coe_coe,
    RestrictedAutomorphyFactor.slash_apply, restrictedAnalyticSubst_polynomialToRestricted,
    aeval_monomial, map_one, one_mul, Finsupp.prod_pow, moebiusAutomorphyFactor_factor,
    ← Finset.prod_mul_distrib, map_prod, map_mul, map_pow, unop_op,
    polynomialToRestricted_C_mul_X_add_C_eq_moebiusNum,
    polynomialToRestricted_C_mul_X_add_C_eq_moebiusDenom, moebiusAutomorphyFactor_subst]
  -- `d^n w^m = (w d)^m d^(n - m)`, and `w d` is the numerator `a z + b`
  exact Finset.prod_congr rfl fun i _ ↦
    (moebiusDenom_pow_mul_moebius_pow (γ i).property (hm i)).symm

variable (R n) in
/-- The inclusion of $`L_n(R)` into $`R\langle z\rangle` as an intertwining map from the untwisted
algebraic slash of {lean}`k`-tuples of matrices in {lean}`moebiusSubmonoid R` to their
weight-{lean}`n` Möbius slash. -/
noncomputable def algWeightToRestrictedIntertwiningMap :
    Representation.IntertwiningMap
      ((algWeightMatrixRep R n).comp
        (MonoidHom.op (MonoidHom.compLeft (moebiusSubmonoid R).subtype (Fin k))))
      (moebiusAutomorphyFactor R n).slashRep.toRepresentation :=
  (algWeightToRestricted R n).intertwiningMap_of_isIntertwiningMap _ _ fun γ P ↦ by
    have hγ : MonoidHom.compLeft (moebiusSubmonoid R).subtype (Fin k) γ.unop =
        fun i ↦ (γ.unop i : Matrix (Fin 2) (Fin 2) R) :=
      funext (MonoidHom.compLeft_apply _ _ γ.unop)
    simpa [hγ, ContRepresentation.toMonoidHom_apply] using
      algWeightToRestricted_algWeightMatrixRep γ.unop P

@[simp]
theorem coe_algWeightToRestrictedIntertwiningMap :
    ⇑(algWeightToRestrictedIntertwiningMap R n) = algWeightToRestricted R n :=
  (rfl)

/-- *The weight-$`(n, s)` slash is the restriction of the twisted Möbius slash.* For invertible
matrices $`\gamma_i` lying in {lean}`moebiusSubmonoid R`, the inclusion of $`L_n(R)` into
$`R\langle z\rangle` carries the weight-$`(n, s)` slash
$`P \mapsto \prod_i \det(\gamma_i)^{s_i} (c_i z_i + d_i)^{n_i} P((a z + b) / (c z + d))` to the
weight-{lean}`n` Möbius slash multiplied by $`\prod_i \det(\gamma_i)^{s_i}`. -/
theorem algWeightToRestricted_algWeightSlash (s : Fin k → ℤ) (γ : Fin k → GL (Fin 2) R)
    (hγ : ∀ i, (γ i : Matrix (Fin 2) (Fin 2) R) ∈ moebiusSubmonoid R) (P : algWeightModule R n) :
    algWeightToRestricted R n (algWeightSlash n s γ P) =
      ((∏ i, Matrix.GeneralLinearGroup.det (γ i) ^ s i : Rˣ) : R) •
        (moebiusAutomorphyFactor R n).slash (op fun i ↦ ⟨γ i, hγ i⟩)
          (algWeightToRestricted R n P) := by
  rw [algWeightSlash_eq_smul, LinearMap.smul_apply, map_smul]
  exact congrArg _ (algWeightToRestricted_algWeightMatrixRep (fun i ↦ ⟨γ i, hγ i⟩) P)

end Moebius

section AnalyticWeight

variable [CompleteSpace R] [NormOneClass R] {O : Type*} [CommRing O] {I : Ideal O}
  {hI : I ≤ Ring.jacobson O} {σ : Fin k → O →+* R} {r : Fin k → ℝ} [∀ i, Fact (0 < r i)]

/-- *The analytic slash of an algebraic weight restricts to the algebraic slash.* For
$`\gamma \in \Sigma_0(I)` acting through ring homomorphisms $`\sigma_i` into the closed unit ball,
the inclusion of $`L_n(R)` into $`R\langle z\rangle` carries the untwisted algebraic slash of the
matrices $`\sigma_i(\gamma)` to the slash of {lean}`γ` for the analytic weight
$`u \mapsto \prod_i \sigma_i(u)^{n_i}`. -/
theorem algWeightToRestricted_algWeightMatrixRep_mapMatrix (n : Fin k → ℕ)
    (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ ≤ r i) (hr : ∀ i, r i < 1)
    (γ : sigma0Submonoid I hI) (P : algWeightModule R n) :
    algWeightToRestricted R n
        (algWeightMatrixRep R n (op fun i ↦ (σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)) P) =
      ((AnalyticWeight.algebraic σ r n).automorphyFactor hσ hσI hr).slash (op γ)
        (algWeightToRestricted R n P) := by
  rw [AnalyticWeight.automorphyFactor_algebraic, RestrictedAutomorphyFactor.comp_slash,
    ← algWeightToRestricted_algWeightMatrixRep]
  simp only [coe_sigma0ToMoebius_apply]

end AnalyticWeight

end TauCeti
