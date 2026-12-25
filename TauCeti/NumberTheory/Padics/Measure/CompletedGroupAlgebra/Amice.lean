/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Measure.AmiceTransform
public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.PadicInt.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.PowerSeries
import TauCeti.NumberTheory.Padics.Measure.Moments
import TauCeti.NumberTheory.Padics.Measure.Pushforward
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import scripts.DocRoles

set_option doc.verso true

/-!
# The Amice transform in the completed group algebra

An integral measure $`\mu` on $`\mathbb{Z}_p` has two descriptions as a power series. Its Amice
transform $`A_{\mu} = \sum_n \mu\left(x \mapsto \binom{x}{n}\right) T^n` is Mathlib's
{name}`AbstractMeasure.amiceTransform`, an isomorphism
$`D(\mathbb{Z}_p, \mathbb{Z}_p) \simeq \mathbb{Z}_p[[T]]` of $`\mathbb{Z}_p`-modules. Its image in
the completed group algebra $`\mathbb{Z}_p[[\mathbb{Z}_p]]`, read in the power-series coordinate
$`T \mapsto [\gamma] - 1` at the topological generator $`\gamma = 1` of $`\mathbb{Z}_p`, is a second
one. This file shows that they agree: formally $`\int [a] \, d\mu(a) = \int (1 + T)^a \, d\mu(a)`,
since $`[a] = [\gamma]^a = (1 + T)^a`.

The comparison is proved for an arbitrary continuous homomorphism
$`\varphi : \mathbb{Z}_p \to \Gamma` into a commutative profinite group $`\Gamma`. The element
$`[\varphi 1] - 1` of $`\mathbb{Z}_p[[\Gamma]]` is topologically nilpotent
({name}`TauCeti.completedGroupAlgebra.isTopologicallyNilpotent_of_map`, as $`\mathbb{Z}_p` is
pro-$`p`), so power series over $`\mathbb{Z}_p` can be evaluated at it, and the image of the
pushforward of $`\mu` along $`\varphi` is the value of $`A_{\mu}` there
({forward}`AbstractMeasure.toCompletedGroupAlgebra_map_eq_aeval_amiceTransform`):

$`\int [\varphi(a)] \, d\mu(a) = A_{\mu}([\varphi(1)] - 1)`.

Both sides are continuous in $`A_{\mu}`, for the weak topology on measures, which the Amice
transform identifies with the coefficientwise topology on series, and for the inverse-limit topology
on $`\mathbb{Z}_p[[\Gamma]]`. They agree on the polynomials, because a polynomial is a combination
of the powers $`(1 + T)^k`, the transforms of the Dirac measures at $`k \in \mathbb{N}`, whose
images are both $`[\varphi 1]^k`. As the polynomials are dense, the two sides agree everywhere.

Read through the power-series coordinate {name}`TauCeti.completedGroupAlgebra.powerSeriesCoordinate`
$`T \mapsto [\gamma] - 1` of the completed group algebra of an infinite procyclic pro-$`p` group
$`\Gamma` with topological generator $`\gamma`, this says that the coordinate of $`A_{\mu}` is the
completed-group-algebra element of the pushforward of $`\mu` along any $`\varphi` with
$`\varphi 1 = \gamma`
({forward}`AbstractMeasure.powerSeriesCoordinate_amiceTransformEquiv_of_apply`). Two cases are
recorded:

* {forward}`AbstractMeasure.powerSeriesCoordinate_amiceTransformEquiv`: for $`\Gamma = \mathbb{Z}_p`
  and $`\gamma = 1`, the power-series coordinate of $`A_{\mu}` is the completed-group-algebra
  element of $`\mu`; so the Dirac measure $`\delta_a` goes to $`[a] = [\gamma^a]`, and $`T` to
  $`[\gamma] - 1`;
* {forward}`AbstractMeasure.powerSeriesCoordinate_unitsPrincipal_amiceTransformEquiv`: the same
  identity transported to the principal units $`1 + q\mathbb{Z}_p` of $`\mathbb{Z}_p^x`,
  {forward_lean}`q = p ^ TauCeti.padicUnitsDepth p`, along $`a \mapsto \gamma^a = \exp(q a)` for the
  generator $`\gamma = \exp q` ({name}`TauCeti.padicUnitsGenerator`), which topologically generates
  them ({name}`TauCeti.topologicallyGenerates_padicUnitsGenerator`).

## References

* J. Rodrigues Jacinto and C. Williams, _An introduction to p-adic L-functions_, the diagram (3.4)
  with Proposition 3.16 and Theorem 3.25.
* P. Colmez, _Fonctions d'une variable p-adique_, Astérisque 330 (2010), §II.2.
-/

public section

noncomputable section

open Topology PowerSeries
open scoped AbstractMeasure PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

namespace TauCeti.completedGroupAlgebra

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] [IsMulCommutative Γ]

/-- The continuous map $`a \mapsto \varphi a` from $`\mathbb{Z}_p` underlying a continuous
homomorphism {lean}`φ : Multiplicative ℤ_[p] →ₜ* Γ`. -/
private abbrev padicIntMap (φ : Multiplicative ℤ_[p] →ₜ* Γ) : C(ℤ_[p], Γ) :=
  φ.toContinuousMap.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩

/-- The image in $`\mathbb{Z}_p[[\Gamma]]` of the pushforward along {lean}`φ` of the measure with
Amice transform $`F`, as a $`\mathbb{Z}_p`-linear map of $`F`. -/
private def amiceIntegral (φ : Multiplicative ℤ_[p] →ₜ* Γ) :
    ℤ_[p]⟦X⟧ →ₗ[ℤ_[p]] completedGroupAlgebra ℤ_[p] Γ :=
  AbstractMeasure.toCompletedGroupAlgebra.toLinearMap ∘ₗ
    AbstractMeasure.map (padicIntMap φ) ∘ₗ AbstractMeasure.amiceTransformEquiv.symm.toLinearMap

omit [TotallyDisconnectedSpace Γ] in
private theorem amiceIntegral_apply (φ : Multiplicative ℤ_[p] →ₜ* Γ) (F : ℤ_[p]⟦X⟧) :
    amiceIntegral φ F = AbstractMeasure.toCompletedGroupAlgebra
      (AbstractMeasure.map (padicIntMap φ) (AbstractMeasure.amiceTransformEquiv.symm F)) :=
  rfl

private theorem continuous_amiceIntegral (φ : Multiplicative ℤ_[p] →ₜ* Γ) :
    Continuous (amiceIntegral φ) := by
  let : TopologicalSpace D(ℤ_[p], ℤ_[p]) := AbstractMeasure.WeakTopology
  let : TopologicalSpace D(Γ, ℤ_[p]) := AbstractMeasure.WeakTopology
  have hA := AbstractMeasure.isHomeomorph_amiceTransformEquiv_weak (p := p)
  rw [LinearEquiv.isHomeomorph_iff] at hA
  exact AbstractMeasure.isHomeomorph_toCompletedGroupAlgebra_weak.continuous.comp
    (((padicIntMap φ).continuous_abstractMeasure_map_weak (R := ℤ_[p]) (E := ℤ_[p])).comp hA.2)

omit [TotallyDisconnectedSpace Γ] in
/-- On the series $`(1 + T)^k`, the transform of the Dirac measure at {lean}`k`, the comparison
gives $`[\varphi 1]^k`. -/
private theorem amiceIntegral_one_add_X_pow (φ : Multiplicative ℤ_[p] →ₜ* Γ) (k : ℕ) :
    amiceIntegral φ ((1 + X) ^ k) = of ℤ_[p] Γ (φ (.ofAdd 1)) ^ k := by
  have hδ : AbstractMeasure.amiceTransformEquiv.symm ((1 + X : ℤ_[p]⟦X⟧) ^ k) =
      AbstractMeasure.dirac ℤ_[p] (k : ℤ_[p]) := by
    rw [LinearEquiv.symm_apply_eq, AbstractMeasure.amiceTransformEquiv_apply,
      AbstractMeasure.amiceTransform_dirac, binomialSeries_nat]
  rw [amiceIntegral_apply, hδ, AbstractMeasure.map_dirac,
    AbstractMeasure.toCompletedGroupAlgebra_dirac, ← map_pow, ← map_pow]
  simp [← ofAdd_nsmul]

omit [TotallyDisconnectedSpace Γ] in
/-- On polynomials the comparison is evaluation at $`[\varphi 1] - 1`. -/
private theorem amiceIntegral_coe (φ : Multiplicative ℤ_[p] →ₜ* Γ) (P : Polynomial ℤ_[p]) :
    amiceIntegral φ P = Polynomial.aeval (of ℤ_[p] Γ (φ (.ofAdd 1)) - 1) P := by
  -- Write `P` as a polynomial in `1 + T`.
  obtain ⟨Q, rfl⟩ : ∃ Q : Polynomial ℤ_[p], Q.comp (Polynomial.X + 1) = P :=
    ⟨P.comp (Polynomial.X - 1), by simp [Polynomial.comp_assoc]⟩
  rw [Polynomial.aeval_comp]
  simp only [map_add, Polynomial.aeval_X, map_one, sub_add_cancel]
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [Polynomial.add_comp, Polynomial.coe_add, map_add, hP, hQ]
  | monomial k c =>
    rw [Polynomial.monomial_comp, ← Polynomial.smul_eq_C_mul]
    push_cast
    rw [map_smul, add_comm X, amiceIntegral_one_add_X_pow, Polynomial.aeval_monomial,
      Algebra.smul_def]

end TauCeti.completedGroupAlgebra

namespace AbstractMeasure

open TauCeti TauCeti.completedGroupAlgebra

section General

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TotallyDisconnectedSpace Γ] [IsMulCommutative Γ]

/-- *The completed-group-algebra element of a pushforward is the Amice transform evaluated at
$`[\varphi 1] - 1`.* For a continuous homomorphism $`\varphi : \mathbb{Z}_p \to \Gamma` into a
commutative profinite group and an integral measure {lean}`μ` on $`\mathbb{Z}_p`, the pushforward of
{lean}`μ` along {lean}`φ` has image $`A_{\mu}([\varphi 1] - 1)` in $`\mathbb{Z}_p[[\Gamma]]`:
formally, $`\int [\varphi(a)] \, d\mu(a) = \int (1 + ([\varphi(1)] - 1))^a \, d\mu(a)`. -/
theorem toCompletedGroupAlgebra_map_eq_aeval_amiceTransform (φ : Multiplicative ℤ_[p] →ₜ* Γ)
    (μ : D(ℤ_[p], ℤ_[p])) :
    toCompletedGroupAlgebra
        (map (φ.toContinuousMap.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩) μ) =
      PowerSeries.aeval
        (isTopologicallyNilpotent_of_map (isProP_multiplicative_padicInt p) φ (.ofAdd 1))
        (amiceTransform μ) := by
  have h := PowerSeries.eval₂_unique (continuous_algebraMap ℤ_[p] _)
    (isTopologicallyNilpotent_of_map (isProP_multiplicative_padicInt p) φ (.ofAdd 1))
    (continuous_amiceIntegral φ)
    fun P ↦ by rw [amiceIntegral_coe, Polynomial.aeval_def]
  rw [PowerSeries.coe_aeval, ← h, amiceIntegral_apply, ← amiceTransformEquiv_apply,
    LinearEquiv.symm_apply_apply]

variable [Infinite Γ]

/-- *The Amice coordinate along a homomorphism $`\mathbb{Z}_p \to \Gamma`.* Let {lean}`γ`
topologically generate the infinite commutative pro-{lean}`p` group {lean}`Γ`, and let
$`\varphi : \mathbb{Z}_p \to \Gamma` be a continuous homomorphism with {lean}`φ 1 = γ`. Then the
power-series coordinate $`T \mapsto [\gamma] - 1` of $`\mathbb{Z}_p[[\Gamma]]` sends the Amice
transform of {lean}`μ` to the completed-group-algebra element of the pushforward of {lean}`μ` along
{lean}`φ`. -/
theorem powerSeriesCoordinate_amiceTransformEquiv_of_apply (hΓ : IsProP p Γ) {γ : Γ}
    (hγ : (Subgroup.closure ({γ} : Set Γ)).topologicalClosure = ⊤)
    (φ : Multiplicative ℤ_[p] →ₜ* Γ) (hφ : φ (.ofAdd 1) = γ) (μ : D(ℤ_[p], ℤ_[p])) :
    powerSeriesCoordinate hΓ hγ (amiceTransformEquiv μ) =
      completedGroupAlgebraEquiv
        (map (φ.toContinuousMap.comp ⟨Multiplicative.ofAdd, continuous_ofAdd⟩)
          μ) := by
  subst hφ
  rw [coe_powerSeriesCoordinate, completedGroupAlgebraEquiv_apply, amiceTransformEquiv_apply,
    toCompletedGroupAlgebra_map_eq_aeval_amiceTransform]

end General

/-- *The Amice coordinate is the completed-group-algebra coordinate.* For an integral measure
{lean}`μ` on $`\mathbb{Z}_p`, the power-series coordinate $`T \mapsto [\gamma] - 1` of
$`\mathbb{Z}_p[[\mathbb{Z}_p]]`, at the topological generator $`\gamma = 1` of $`\mathbb{Z}_p`,
sends the Amice transform of {lean}`μ` to the completed-group-algebra element of {lean}`μ`. In
particular the Dirac measure $`\delta_a`, with transform $`(1 + T)^a`, goes to $`[a] = [\gamma^a]`.
-/
theorem powerSeriesCoordinate_amiceTransformEquiv (μ : D(ℤ_[p], ℤ_[p])) :
    powerSeriesCoordinate (isProP_multiplicative_padicInt p)
        (topologicallyGenerates_ofAdd_one_padicInt p) (amiceTransformEquiv μ) =
      completedGroupAlgebraEquiv (map ⟨Multiplicative.ofAdd, continuous_ofAdd⟩ μ) := by
  convert powerSeriesCoordinate_amiceTransformEquiv_of_apply (isProP_multiplicative_padicInt p)
    (topologicallyGenerates_ofAdd_one_padicInt p) (ContinuousMonoidHom.id _) rfl μ using 4
  ext
  simp

/-- *The Amice coordinate on the principal units.* Transport of
{name}`powerSeriesCoordinate_amiceTransformEquiv` to the principal units $`1 + q\mathbb{Z}_p` of
$`\mathbb{Z}_p^x`, where {forward_lean}`q = p ^ padicUnitsDepth p`, along the isomorphism
$`a \mapsto \gamma^a = \exp(q a)` from $`\mathbb{Z}_p`: the power-series coordinate
$`T \mapsto [\gamma] - 1` at the generator $`\gamma = \exp q` sends the Amice transform of {lean}`μ`
to the completed-group-algebra element of the pushforward of {lean}`μ`. -/
theorem powerSeriesCoordinate_unitsPrincipal_amiceTransformEquiv (μ : D(ℤ_[p], ℤ_[p])) :
    powerSeriesCoordinate (isProP_unitsPrincipal p (padicUnitsDepth_pos p))
        topologicallyGenerates_padicUnitsGenerator (amiceTransformEquiv μ) =
      completedGroupAlgebraEquiv
        (map ⟨fun a ↦ (unitsPrincipalLogEquiv p).symm (.ofAdd a),
          (unitsPrincipalLogEquiv p).symm.continuous.comp continuous_ofAdd⟩ μ) := by
  convert powerSeriesCoordinate_amiceTransformEquiv_of_apply (φ := (unitsPrincipalLogEquiv
    p).symm.toContinuousMonoidHom)
    (isProP_unitsPrincipal p (padicUnitsDepth_pos p)) topologicallyGenerates_padicUnitsGenerator
    unitsPrincipalLogEquiv_symm_ofAdd_one μ using 4
  ext
  simp

/-- The Dirac measure at `a`, with Amice transform `(1 + T) ^ a`, has coordinate `[a] = [γ ^ a]`. -/
example (a : ℤ_[p]) :
    powerSeriesCoordinate (isProP_multiplicative_padicInt p)
        (topologicallyGenerates_ofAdd_one_padicInt p) (amiceTransformEquiv (dirac ℤ_[p] a)) =
      of ℤ_[p] (Multiplicative ℤ_[p]) (Multiplicative.ofAdd a) := by
  rw [powerSeriesCoordinate_amiceTransformEquiv, map_dirac, completedGroupAlgebraEquiv_apply,
    toCompletedGroupAlgebra_dirac, ContinuousMap.coe_mk]

end AbstractMeasure

end
