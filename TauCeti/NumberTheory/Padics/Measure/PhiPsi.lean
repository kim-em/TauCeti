/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.NumberTheory.Padics.Division
public import TauCeti.NumberTheory.Padics.Measure.Moments
public import TauCeti.NumberTheory.Padics.Measure.Multiples
public import TauCeti.NumberTheory.Padics.Measure.Pushforward
import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.PowerSeries.Order
import scripts.DocRoles

set_option doc.verso true

/-!
# The operators $`\varphi` and $`\psi` on measures on $`\mathbb{Z}_p`

For a measure $`\mu` on $`\mathbb{Z}_p`, the measure $`\varphi \mu` is the pushforward of $`\mu`
along multiplication by $`p`, and $`\psi \mu` restricts $`\mu` to the clopen subset $`p\mathbb{Z}_p`
and transports it back along $`p x \mapsto x`:

$`(\varphi \mu)(f) = \mu(x \mapsto f(p x))`,
$`(\psi \mu)(f) = \mu(x \mapsto \text{if } p \mid x \text{ then } f(x / p) \text{ else } 0)`.

The second test function is continuous because $`p\mathbb{Z}_p` is clopen; it is
$`\chi \cdot (f \circ \operatorname{divideByP}(p))` (with {name}`PadicInt.divideByP`), where $`\chi`
is the characteristic function of $`p\mathbb{Z}_p`. There is no averaging factor $`p^{-1}`. These
are the operators of the Cartier decomposition of measures: $`\psi` is a left inverse of $`\varphi`,
and $`\varphi \psi` is the ambient projector onto measures supported on $`p\mathbb{Z}_p`. Its
complement $`1 - \varphi \psi` is the ambient unit-support projector
{name}`AbstractMeasure.unitRestriction`: its values remain measures on $`\mathbb{Z}_p`. The
intrinsic restriction $`\operatorname{restrictUnits}` returns a measure on the unit group
$`\mathbb{Z}_p^x`. Since $`\varphi` is injective, the second identity alone determines $`\psi`. On
Amice transforms $`\varphi` is the substitution $`T \mapsto (1 + T)^p - 1`, the coefficientwise form
of $`(1 + T)^{p x} = ((1 + T)^p)^x`.

The algebraic statements are made on $`D(\mathbb{Z}_p, R)` for a topological commutative ring $`R`.
The Amice-transform substitution formula for $`\varphi` also uses an $`\mathbb{Z}_p`-algebra
structure on $`R` with continuous scalar action. The series operator
{forward (full := TauCeti.psiSeries)}`psiSeries`, its left-inverse formula, and the series formula
for the ambient unit-support projector use the integral Amice equivalence and are stated only for
coefficients in $`\mathbb{Z}_p`. Over a nontrivially normed field, $`\varphi` preserves and $`\psi`
does not increase the continuous-dual norm.

## Main definitions

* {forward}`AbstractMeasure.phiMeasure`: pushforward along $`x \mapsto p x`.
* {forward}`AbstractMeasure.psiMeasure`: restriction to $`p\mathbb{Z}_p` followed by transport along
  $`p x \mapsto x`.
* {forward}`TauCeti.psiSeries`: the transport of
  {forward (full := AbstractMeasure.psiMeasure)}`psiMeasure` through the integral Amice equivalence.

## Main results

* {forward}`AbstractMeasure.amiceTransform_map_mulLeft_natCast`: pushforward along $`x \mapsto m x`
  is the substitution $`T \mapsto (1 + T)^m - 1` on Amice transforms.
* {forward}`AbstractMeasure.amiceTransform_phiMeasure`:
  $`A_{\varphi \mu} (T) = A_{\mu} ((1 + T)^p - 1)`.
* {forward}`TauCeti.psiSeries_phi`: series psi is a left inverse of Frobenius substitution.
* {forward}`AbstractMeasure.amiceTransform_unitRestriction`: the ambient unit-support projector is
  the series projector $`F \mapsto F - \operatorname{psiSeries}(p, F)((1 + X)^p - 1)`.
* {forward}`AbstractMeasure.psiMeasure_phiMeasure`: $`\psi(\varphi \mu) = \mu`.
* {forward}`AbstractMeasure.phiMeasure_psiMeasure`: $`\varphi(\psi \mu)` is the restriction of
  $`\mu` to $`p\mathbb{Z}_p`.
* {forward}`AbstractMeasure.unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure`:
  $`1 - \varphi \psi` is the ambient unit-support projector on measures on $`\mathbb{Z}_p`.
* {forward}`AbstractMeasure.existsUnique_psiMeasure`: $`\psi` is the unique linear map with
  $`\varphi \psi` the restriction to $`p\mathbb{Z}_p`.
* {forward}`AbstractMeasure.norm_toCLMEquiv_phiMeasure`,
  {forward}`AbstractMeasure.norm_toCLMEquiv_psiMeasure_le`: the norm estimates over a nontrivially
  normed field.

## References

* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §I.3 and §II.2.
* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, §3.5.5.
-/

public noncomputable section

open ContinuousMap PowerSeries
open scoped AbstractMeasure

variable {p : ℕ} [Fact p.Prime]

namespace AbstractMeasure

section Phi

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

/-- The operator $`\varphi` on measures on $`\mathbb{Z}_p`: pushforward along multiplication by
{lean}`p`, so that $`(\varphi \mu)(f) = \mu(x \mapsto f(p x))`. -/
def phiMeasure : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R) :=
  map (ContinuousMap.mulLeft (p : ℤ_[p]))

/-- $`\varphi` is pushforward along multiplication by {lean}`p`. -/
theorem phiMeasure_eq_map :
    (phiMeasure : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R)) = map (ContinuousMap.mulLeft (p : ℤ_[p])) :=
  (rfl)

/-- $`\varphi \mu` integrates {lean}`f` to the integral of
{lean}`fun x : ℤ_[p] => f ((p : ℤ_[p]) * x)`. -/
@[simp]
theorem phiMeasure_apply (μ : D(ℤ_[p], R)) (f : C(ℤ_[p], R)) :
    phiMeasure μ f = μ (f.comp (ContinuousMap.mulLeft (p : ℤ_[p]))) :=
  map_apply _ μ f

/-- $`\varphi` sends the Dirac measure at {lean}`x` to the Dirac measure at {lean}`(p : ℤ_[p]) * x`.
-/
@[simp]
theorem phiMeasure_dirac (x : ℤ_[p]) : phiMeasure (dirac R x) = dirac R ((p : ℤ_[p]) * x) :=
  map_dirac _ x

/-- $`\varphi` preserves the total mass {lean}`μ 1`. -/
theorem phiMeasure_apply_one (μ : D(ℤ_[p], R)) : phiMeasure μ 1 = μ 1 := by
  rw [phiMeasure_apply, one_comp]

/-- $`\varphi` multiplies the {lean}`k`-th moment of an integral measure by $`p^k`:
$`(\varphi \mu) (x^k) = p^k \mu (x^k)`. -/
theorem phiMeasure_apply_id_pow (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    phiMeasure μ (ContinuousMap.id ℤ_[p] ^ k) =
      (p : ℤ_[p]) ^ k * μ (ContinuousMap.id ℤ_[p] ^ k) := by
  rw [phiMeasure_apply, ← smul_eq_mul, ← map_smul]
  congr 1
  ext x
  simp [mul_pow]

variable [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R]

/-- *The Amice transform of a dilation*: the pushforward along multiplication by {lean}`m` composes
the Amice transform with $`T \mapsto (1 + T)^m - 1`. -/
theorem amiceTransform_map_mulLeft_natCast (m : ℕ) (μ : D(ℤ_[p], R)) :
    amiceTransform (map (ContinuousMap.mulLeft (m : ℤ_[p])) μ) =
      (amiceTransform μ).subst ((1 + X : R⟦X⟧) ^ m - 1) := by
  set G : ℤ⟦X⟧ := (1 + X) ^ m - 1
  have hG : constantCoeff ((1 + X : R⟦X⟧) ^ m - 1) = 0 := by simp
  -- Over `R`, the coefficients of the powers of the substituted series are those of `G`.
  have hcoeff (n k : ℕ) : coeff n (((1 + X : R⟦X⟧) ^ m - 1) ^ k) = ((coeff n (G ^ k) : ℤ) : R) := by
    rw [show (1 + X : R⟦X⟧) ^ m - 1 = PowerSeries.map (Int.castRingHom R) G by simp [G], ← map_pow,
      coeff_map, eq_intCast]
  -- The Mahler function `x ↦ (m x choose n)`, with values in `R`, in the Mahler basis.
  have hmahler (n : ℕ) :
      ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))).comp (ContinuousMap.mulLeft (m : ℤ_[p])) =
        ∑ k ∈ Finset.range (n + 1), ((coeff n (G ^ k) : ℤ) : R) •
          ((mahler k : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], R))) := by
    ext x
    simp only [comp_apply, coe_mulLeft, smul_apply', _root_.one_apply,
      PadicInt.mahler_natCast_mul, G, Finset.sum_smul, FunLike.coe_sum, Finset.sum_apply,
      _root_.smul_apply, mul_smul, Int.cast_smul_eq_zsmul]
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hG),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun k hk ↦ ?_]
  · rw [coeff_amiceTransform, map_apply, hmahler, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [hcoeff, coeff_amiceTransform, mul_comm]
  · -- Only the powers `k ≤ n` of a series without constant term contribute to `T ^ n`.
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    refine hk ?_
    rw [coeff_pow_eq_zero_of_lt hG (by lia : n < k), smul_zero]

/-- *The Amice transform of $`\varphi \mu`* is the Amice transform of {lean}`μ` composed with
$`T \mapsto (1 + T)^p - 1`: $`A_{\varphi \mu} (T) = A_{\mu} ((1 + T)^p - 1)`. -/
theorem amiceTransform_phiMeasure (μ : D(ℤ_[p], R)) :
    amiceTransform (phiMeasure μ) = (amiceTransform μ).subst ((1 + X : R⟦X⟧) ^ p - 1) := by
  rw [phiMeasure_eq_map, amiceTransform_map_mulLeft_natCast]

end Phi

section Psi

variable {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]

local instance : ContinuousMul C(ℤ_[p], R) :=
  ContinuousMap.instContinuousMulOfLocallyCompactSpace

/-- The operator $`\psi` on measures on $`\mathbb{Z}_p`: restriction to $`p\mathbb{Z}_p` followed by
transport along $`p x \mapsto x`, that is, pushforward along {lean}`PadicInt.divideByP p` of the
restriction to $`p\mathbb{Z}_p`. -/
def psiMeasure : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R) :=
  map (PadicInt.divideByP p) ∘ₗ restrictMultiples

/-- $`\psi \mu` integrates {lean}`f` to the integral of
$`x \mapsto \text{if } p \mid x \text{ then } f(x / p) \text{ else } 0`. -/
@[simp]
theorem psiMeasure_apply (μ : D(ℤ_[p], R)) (f : C(ℤ_[p], R)) :
    psiMeasure μ f = μ (pMultiplesIndicator p R * f.comp (PadicInt.divideByP p)) := by
  rw [psiMeasure, LinearMap.comp_apply, map_apply, restrictMultiples_apply]

/-- Psi on measures is continuous for the weak topologies. This statement does not
require complete or ultrametric coefficients. -/
theorem continuous_psiMeasure_weak {R : Type*} [NormedCommRing R] :
    @Continuous _ _ (WeakTopology (X := ℤ_[p]) (R := R) (E := R))
      (WeakTopology (X := ℤ_[p]) (R := R) (E := R)) (psiMeasure (p := p) (R := R)) := by
  let : TopologicalSpace D(ℤ_[p], R) := WeakTopology
  have heval : Continuous (fun μ : D(ℤ_[p], R) ↦ fun f : C(ℤ_[p], R) ↦ μ f) :=
    continuous_induced_dom
  refine continuous_induced_rng.mpr <| continuous_pi fun f ↦ ?_
  simpa only [psiMeasure_apply, Function.comp_def] using
    (continuous_apply (pMultiplesIndicator (p := p) (R := R) *
      f.comp (PadicInt.divideByP p))).comp heval

/-- $`\psi` is a left inverse of $`\varphi`. -/
@[simp]
theorem psiMeasure_phiMeasure (μ : D(ℤ_[p], R)) : psiMeasure (phiMeasure μ) = μ := by
  ext f
  rw [psiMeasure_apply, phiMeasure_apply]
  congr 1
  ext x
  simp [pMultiplesIndicator_eq_one (dvd_mul_right (p : ℤ_[p]) x)]

/-- $`\varphi \psi` is the restriction to $`p\mathbb{Z}_p`. -/
@[simp]
theorem phiMeasure_psiMeasure (μ : D(ℤ_[p], R)) :
    phiMeasure (psiMeasure μ) = restrictMultiples μ := by
  ext f
  rw [phiMeasure_apply, psiMeasure_apply, restrictMultiples_apply]
  congr 1
  ext x
  by_cases hx : (p : ℤ_[p]) ∣ x
  · simp [hx, PadicInt.mul_divideByP p hx]
  · simp [hx]

/-- $`\psi \circ \varphi` is the identity. -/
theorem psiMeasure_comp_phiMeasure :
    (psiMeasure ∘ₗ phiMeasure : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R)) = LinearMap.id :=
  LinearMap.ext psiMeasure_phiMeasure

/-- $`\varphi \circ \psi` is the restriction to $`p\mathbb{Z}_p`. -/
theorem phiMeasure_comp_psiMeasure :
    (phiMeasure ∘ₗ psiMeasure : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R)) = restrictMultiples :=
  LinearMap.ext phiMeasure_psiMeasure

/-- $`\varphi` is injective. -/
theorem phiMeasure_injective : Function.Injective (phiMeasure : D(ℤ_[p], R) → D(ℤ_[p], R)) :=
  Function.LeftInverse.injective psiMeasure_phiMeasure

/-- $`\psi` is surjective, since $`\psi \varphi = id`. -/
theorem psiMeasure_surjective : Function.Surjective (psiMeasure : D(ℤ_[p], R) → D(ℤ_[p], R)) :=
  Function.LeftInverse.surjective psiMeasure_phiMeasure

/-- $`1 - \varphi \psi` is the ambient unit-support projector on measures on $`\mathbb{Z}_p`.
The intrinsic restriction $`\operatorname{restrictUnits}` returns measures on $`\mathbb{Z}_p^x`. -/
theorem unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure :
    unitRestriction (p := p) (R := R) = LinearMap.id - phiMeasure ∘ₗ psiMeasure := by
  rw [phiMeasure_comp_psiMeasure, unitRestriction_eq_sub]

/-- Vanishing of psi is equivalent to vanishing of restriction to multiples of {lean}`p`. -/
theorem psiMeasure_eq_zero_iff_restrictMultiples_eq_zero (μ : D(ℤ_[p], R)) :
    psiMeasure μ = 0 ↔ restrictMultiples μ = 0 := by
  constructor
  · intro h
    rw [← phiMeasure_psiMeasure, h, map_zero]
  · intro h
    apply phiMeasure_injective
    rw [phiMeasure_psiMeasure, h, map_zero]

/-- The unit projector fixes exactly the kernel of psi. -/
theorem unitRestriction_eq_self_iff_psiMeasure_eq_zero (μ : D(ℤ_[p], R)) :
    unitRestriction μ = μ ↔ psiMeasure μ = 0 := by
  rw [unitRestriction_eq_self_iff_restrictMultiples_eq_zero,
    psiMeasure_eq_zero_iff_restrictMultiples_eq_zero]

/-- $`\psi` kills the unit restriction of every measure. -/
@[simp]
theorem psiMeasure_unitRestriction (μ : D(ℤ_[p], R)) : psiMeasure (unitRestriction μ) = 0 :=
  (psiMeasure_eq_zero_iff_restrictMultiples_eq_zero _).2 (restrictMultiples_unitRestriction μ)

/-- Dilation by a unit preserves the kernel of measure psi. -/
theorem psiMeasure_map_mulLeft_unit_eq_zero
    (μ : D(ℤ_[p], R)) (a : ℤ_[p]ˣ) (hμ : psiMeasure μ = 0) :
    psiMeasure (map (ContinuousMap.mulLeft (a : ℤ_[p])) μ) = 0 := by
  rw [← unitRestriction_eq_self_iff_psiMeasure_eq_zero] at hμ ⊢
  rw [unitRestriction_map_mulLeft_unit, hμ]

/-- *$`\psi` is determined by $`\varphi`*: it is the unique linear map $`\psi` for which
$`\varphi \psi` is the restriction to $`p\mathbb{Z}_p`. Such a map is automatically a left inverse
of $`\varphi` ({name}`psiMeasure_comp_phiMeasure`). -/
theorem existsUnique_psiMeasure :
    ∃! ψ : D(ℤ_[p], R) →ₗ[R] D(ℤ_[p], R), phiMeasure ∘ₗ ψ = restrictMultiples := by
  refine ⟨psiMeasure, phiMeasure_comp_psiMeasure, fun ψ hψ ↦ LinearMap.ext fun μ ↦ ?_⟩
  refine phiMeasure_injective ?_
  rw [← LinearMap.comp_apply, hψ, phiMeasure_psiMeasure]

/-- $`\psi` sends the Dirac measure at {lean}`(p : ℤ_[p]) * x` to the Dirac measure at {lean}`x`. -/
@[simp]
theorem psiMeasure_dirac_mul (x : ℤ_[p]) : psiMeasure (dirac R ((p : ℤ_[p]) * x)) = dirac R x := by
  rw [← phiMeasure_dirac, psiMeasure_phiMeasure]

/-- $`\psi` kills the Dirac measure at a unit of $`\mathbb{Z}_p`. -/
@[simp]
theorem psiMeasure_dirac_of_not_dvd {x : ℤ_[p]} (hx : ¬(p : ℤ_[p]) ∣ x) :
    psiMeasure (dirac R x) = 0 := by
  rw [psiMeasure, LinearMap.comp_apply, restrictMultiples_dirac_of_not_dvd hx, map_zero]

end Psi

section Norm

variable {K : Type*} [NontriviallyNormedField K]

/-- $`\psi` does not increase the continuous-dual norm of a measure. -/
theorem norm_toCLMEquiv_psiMeasure_le (μ : D(ℤ_[p], K)) :
    ‖toCLMEquiv (psiMeasure μ)‖ ≤ ‖toCLMEquiv μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  rw [coe_toCLMEquiv, psiMeasure_apply, ← coe_toCLMEquiv μ]
  refine ((toCLMEquiv μ).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  rw [_root_.mul_apply, norm_mul]
  by_cases hx : (p : ℤ_[p]) ∣ x
  · rw [pMultiplesIndicator_eq_one hx, norm_one, one_mul, comp_apply]
    exact ContinuousMap.norm_coe_le_norm f _
  · rw [pMultiplesIndicator_eq_zero hx, norm_zero, zero_mul]
    exact norm_nonneg _

/-- $`\varphi` preserves the continuous-dual norm of a measure. -/
@[simp]
theorem norm_toCLMEquiv_phiMeasure (μ : D(ℤ_[p], K)) :
    ‖toCLMEquiv (phiMeasure μ)‖ = ‖toCLMEquiv μ‖ := by
  refine le_antisymm (norm_toCLMEquiv_map_le μ _) ?_
  simpa using norm_toCLMEquiv_psiMeasure_le (phiMeasure μ)

end Norm

section Examples

variable {R : Type*} [NormedCommRing R]

/-- `ψ` fixes the Dirac measure at `0`. -/
example : psiMeasure (dirac R (0 : ℤ_[p])) = dirac R 0 := by
  simpa using psiMeasure_dirac_mul (R := R) (p := p) 0

/-- At `p = 3`, `φ δ₂ = δ₆`. -/
example : phiMeasure (dirac R (2 : ℤ_[3])) = dirac R 6 := by
  rw [phiMeasure_dirac]
  norm_num

/-- At `p = 3`, `ψ δ₆ = δ₂`. -/
example : psiMeasure (dirac R (6 : ℤ_[3])) = dirac R 2 := by
  have h : ((3 : ℕ) : ℤ_[3]) * 2 = 6 := by norm_num
  rw [← h, psiMeasure_dirac_mul]

/-- At `p = 3`, `ψ δ₁ = 0`, since `1` is a unit. -/
example : psiMeasure (dirac R (1 : ℤ_[3])) = 0 :=
  psiMeasure_dirac_of_not_dvd fun h ↦ PadicInt.p_nonunit (isUnit_of_dvd_one h)

end Examples

end AbstractMeasure

namespace TauCeti

open AbstractMeasure

variable (p)

/-- Psi on integral power series, obtained from restriction to $`p\mathbb{Z}_p` followed by
pushforward along $`x \mapsto x / p` through the integral Amice equivalence. It is a linear map. -/
def psiSeries : ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] ℤ_[p]⟦X⟧ :=
  amiceTransformEquiv.conj psiMeasure

variable {p}

/-- Series psi is the transport of measure psi through the integral Amice equivalence. -/
theorem psiSeries_eq_transport :
    psiSeries p = amiceTransformEquiv.toLinearMap ∘ₗ psiMeasure ∘ₗ
      amiceTransformEquiv.symm.toLinearMap := (rfl)

/-- The measure-theoretic description of series psi. -/
theorem psiSeries_apply (F : ℤ_[p]⟦X⟧) :
    psiSeries p F = amiceTransform (psiMeasure (amiceTransformEquiv.symm F)) := by
  simp only [psiSeries, LinearEquiv.conj_apply_apply, amiceTransformEquiv_apply]

/-- The Amice transform intertwines measure psi and series psi. -/
@[simp↓]
theorem psiSeries_amiceTransform (μ : D(ℤ_[p], ℤ_[p])) :
    psiSeries p μ.amiceTransform = (psiMeasure μ).amiceTransform := by
  simp only [psiSeries, LinearEquiv.conj_apply_apply, ← amiceTransformEquiv_apply,
    LinearEquiv.symm_apply_apply]

/-- Series psi is a left inverse of Frobenius substitution. -/
@[simp]
theorem psiSeries_phi (F : ℤ_[p]⟦X⟧) :
    psiSeries p (F.subst ((1 + X) ^ p - 1)) = F := by
  obtain ⟨μ, rfl⟩ := amiceTransformEquiv.surjective F
  rw [amiceTransformEquiv_apply, ← amiceTransform_phiMeasure,
    psiSeries_amiceTransform, psiMeasure_phiMeasure]

/-- Frobenius after psi is the Amice transform of restriction to $`p\mathbb{Z}_p`. -/
theorem subst_psiSeries_amiceTransform (μ : D(ℤ_[p], ℤ_[p])) :
    (psiSeries p μ.amiceTransform).subst ((1 + X) ^ p - 1) =
      (restrictMultiples μ).amiceTransform := by
  rw [psiSeries_amiceTransform, ← amiceTransform_phiMeasure, phiMeasure_psiMeasure]

/-- Series psi kills the Amice transform of {lean}`μ` iff {lean}`μ` is supported on
$`\mathbb{Z}_p^x`, i.e. its restriction to $`p\mathbb{Z}_p` vanishes. -/
theorem psiSeries_amiceTransform_eq_zero_iff (μ : D(ℤ_[p], ℤ_[p])) :
    psiSeries p μ.amiceTransform = 0 ↔ restrictMultiples μ = 0 := by
  rw [psiSeries_amiceTransform, map_eq_zero_iff _ injective_amiceTransform,
    psiMeasure_eq_zero_iff_restrictMultiples_eq_zero]

/-- Psi divides the exponent by {lean}`p` on binomial series with exponent in $`p\mathbb{Z}_p`. -/
@[simp]
theorem psiSeries_binomialSeries_mul (x : ℤ_[p]) :
    psiSeries p (binomialSeries ℤ_[p] ((p : ℤ_[p]) * x)) = binomialSeries ℤ_[p] x := by
  rw [← amiceTransform_dirac, psiSeries_amiceTransform, psiMeasure_dirac_mul,
    amiceTransform_dirac]

/-- Psi kills binomial series whose exponent is a unit. -/
@[simp]
theorem psiSeries_binomialSeries_of_not_dvd {x : ℤ_[p]} (hx : ¬ (p : ℤ_[p]) ∣ x) :
    psiSeries p (binomialSeries ℤ_[p] x) = 0 := by
  rw [← amiceTransform_dirac, psiSeries_amiceTransform, psiMeasure_dirac_of_not_dvd hx,
    map_zero]

/-- Psi fixes the constant series one. -/
@[simp]
theorem psiSeries_one : psiSeries p 1 = 1 := by
  simpa only [mul_zero, binomialSeries_zero] using psiSeries_binomialSeries_mul (p := p) 0

/-- Psi kills $`1 + X`, the transform of the Dirac mass at the unit one. -/
@[simp]
theorem psiSeries_one_add_X : psiSeries p (1 + X) = 0 := by
  have hunit : ¬ (p : ℤ_[p]) ∣ 1 := fun h ↦ PadicInt.p_nonunit (isUnit_of_dvd_one h)
  have h := psiSeries_binomialSeries_of_not_dvd hunit
  rw [← Nat.cast_one (R := ℤ_[p]), binomialSeries_nat, pow_one] at h
  exact h

/-- Psi divides the exponent of a natural power of $`1 + X` by {lean}`p` when {lean}`p` divides it,
and kills the power otherwise. -/
@[simp]
theorem psiSeries_one_add_X_pow (n : ℕ) :
    psiSeries p ((1 + X) ^ n) = if p ∣ n then (1 + X) ^ (n / p) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have hk := psiSeries_binomialSeries_mul (p := p) (k : ℤ_[p])
    rw [← Nat.cast_mul, binomialSeries_nat, binomialSeries_nat] at hk
    rwa [Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos]
  · have hn : ¬ (p : ℤ_[p]) ∣ (n : ℤ_[p]) := by
      simpa using (PadicInt.pow_p_dvd_natCast_iff (p := p) 1 n).not.mpr (by simpa using h)
    simpa using psiSeries_binomialSeries_of_not_dvd hn

-- Psi divides the exponent by the prime on atoms in pℤ_p; it does not average their mass.
example : psiSeries 3 ((1 + X) ^ 3) = 1 + X := by
  have h := psiSeries_binomialSeries_mul (p := 3) 1
  rw [mul_one, binomialSeries_nat, ← Nat.cast_one (R := ℤ_[3]), binomialSeries_nat,
    pow_one] at h
  exact h

end TauCeti

namespace AbstractMeasure

/-- The ambient unit-support projector on measures on $`\mathbb{Z}_p` corresponds to the unit
projector on integral Amice transforms. The intrinsic restriction $`\operatorname{restrictUnits}`
takes values in measures on the unit group. -/
theorem amiceTransform_unitRestriction (μ : D(ℤ_[p], ℤ_[p])) :
    (unitRestriction μ).amiceTransform =
      μ.amiceTransform - (TauCeti.psiSeries p μ.amiceTransform).subst ((1 + X) ^ p - 1) := by
  rw [TauCeti.subst_psiSeries_amiceTransform, unitRestriction_eq_sub, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub]

end AbstractMeasure
