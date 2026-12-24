/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Prod
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Prod
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator of split data is the direct sum of its blocks

Let $`(V_1, \omega_1)` and $`(V_2, \omega_2)` be finite-dimensional symplectic inner product spaces
with Floer data $`(J_1, K_{s,1}, K_{t,1})`, $`(J_2, K_{s,2}, K_{t,2})` and maps $`u_1`, $`u_2` from
a planar domain $`U` with a conformal weight $`\rho`. On the Euclidean direct sum
{forward_lean}`WithLp 2 (V₁ × V₂)` with the direct-sum form $`\omega_1 \oplus \omega_2`
({name}`TauCeti.SymplecticForm.prodL2`), take the split data: the block-sum structures
$`J_1 \oplus J_2`, the split Hamiltonians $`K_1 + K_2` and the map $`u = (u_1, u_2)`. This file
proves that the realization $`D_u : W^{1,2}_0(U, V_1 \oplus V_2) \to L^2(U, V_1 \oplus V_2)` of the
linearized Floer operator ({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator`) is the
direct sum of the realizations of the two factors:

* its coefficient field on conformal jets is block-diagonal
  ({forward}`TauCeti.SymplecticForm.floerConformalJetCoeff_prodL2_apply`), since the zeroth-order
  part of the linearized operator of split data is the block sum of those of the factors
  ({name}`TauCeti.SymplecticForm.floerLinearizationCoeff_prodL2`);
* hence $`D_u` is Fredholm exactly when both factor operators are
  ({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_prodL2_iff`), and then
  its index is the sum of their indices
  ({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_prodL2`), by the splitting
  of block-diagonal first-order operators
  ({name}`TauCeti.ConformalSobolev.isFredholm_jetOperator_comp_subtypeL_iff_of_withLpProd`,
  {name}`TauCeti.ConformalSobolev.index_jetOperator_comp_subtypeL_of_withLpProd`).

Both theorems hold for every measurable domain $`U` and every weight $`\rho`, the pair-of-pants
domain included. This is the direct-sum property of the index of the linearized Floer operator.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, Appendix C.1, on the axioms of the index of real Cauchy–Riemann
  operators, among them additivity under direct sums.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the index of the pair-of-pants operator.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.SymplecticForm

variable {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [FiniteDimensional ℝ V₂]
variable {ω₁ : SymplecticForm V₁} {ω₂ : SymplecticForm V₂}
  {J₁ : ℝ × ℝ → V₁ → V₁ →L[ℝ] V₁} {J₂ : ℝ × ℝ → V₂ → V₂ →L[ℝ] V₂}
  {Ks₁ Kt₁ : ℝ × ℝ → V₁ → ℝ} {Ks₂ Kt₂ : ℝ × ℝ → V₂ → ℝ} {u₁ : ℝ × ℝ → V₁} {u₂ : ℝ × ℝ → V₂}
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- *The coefficient field on conformal jets of split data is block-diagonal.* At a point where the
maps and structures are differentiable and the Hamiltonians are $`C^2`, the coefficient field of the
linearized Floer operator of the split data on the jets of {lean}`WithLp 2 (V₁ × V₂)` acts as the
coefficient field of the first factor on the first components of a jet and as that of the second
factor on the second components. -/
theorem floerConformalJetCoeff_prodL2_apply {z : ℝ × ℝ} (hJ₁ : DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : DifferentiableAt ℝ (J₂ z) (u₂ z)) (hKs₁ : ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ContDiffAt ℝ 2 (Ks₂ z) (u₂ z)) (hKt₁ : ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : DifferentiableAt ℝ u₁ z)
    (hu₂ : DifferentiableAt ℝ u₂ z)
    (v : WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂) × WithLp 2 (V₁ × V₂)) :
    (ω₁.prodL2 ω₂).floerConformalJetCoeff ρ
        (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z)) z v =
      WithLp.toLp 2
        (ω₁.floerConformalJetCoeff ρ J₁ Ks₁ Kt₁ u₁ z
          (ConformalSobolev.jetMap (WithLp.fstL 2 ℝ V₁ V₂) v),
        ω₂.floerConformalJetCoeff ρ J₂ Ks₂ Kt₂ u₂ z
          (ConformalSobolev.jetMap (WithLp.sndL 2 ℝ V₁ V₂) v)) := by
  rw [floerConformalJetCoeff_apply, floerConformalJetCoeff_apply, floerConformalJetCoeff_apply,
    floerLinearizationCoeff_prodL2 ω₁ ω₂ hJ₁ hJ₂ hKs₁ hKs₂ hKt₁ hKt₂ hu₁ hu₂]
  simp [WithLp.ext_iff, Prod.ext_iff]

/-- The coefficient field of split data on conformal jets is block-diagonal almost everywhere on
a measurable set {lean}`U` along which the data are regular. -/
private theorem ae_floerConformalJetCoeff_prodL2 (hU : MeasurableSet U)
    (hJ₁ : ∀ z ∈ U, DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : ∀ z ∈ U, DifferentiableAt ℝ (J₂ z) (u₂ z))
    (hKs₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₂ z) (u₂ z))
    (hKt₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : ∀ z ∈ U, DifferentiableAt ℝ u₁ z)
    (hu₂ : ∀ z ∈ U, DifferentiableAt ℝ u₂ z) :
    ∀ᵐ z ∂(volume.restrict U), ∀ v, (ω₁.prodL2 ω₂).floerConformalJetCoeff ρ
        (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z)) z v =
      WithLp.toLp 2
        (ω₁.floerConformalJetCoeff ρ J₁ Ks₁ Kt₁ u₁ z
          (ConformalSobolev.jetMap (WithLp.fstL 2 ℝ V₁ V₂) v),
        ω₂.floerConformalJetCoeff ρ J₂ Ks₂ Kt₂ u₂ z
          (ConformalSobolev.jetMap (WithLp.sndL 2 ℝ V₁ V₂) v)) :=
  ae_restrict_of_forall_mem hU fun z hz ↦ floerConformalJetCoeff_prodL2_apply (hJ₁ z hz)
    (hJ₂ z hz) (hKs₁ z hz) (hKs₂ z hz) (hKt₁ z hz) (hKt₂ z hz) (hu₁ z hz) (hu₂ z hz)

/-- *The linearized Floer operator of split data is Fredholm exactly when both blocks are.* On a
measurable domain {lean}`U` along which the maps and structures are differentiable and the
Hamiltonians are $`C^2`, and where the coefficient fields of the two factors are essentially
bounded, the realization on $`W^{1,2}_0(U, \operatorname{WithLp}(2, V_1 \times V_2))` of the
linearized Floer operator of the split data is Fredholm if and only if the realizations of the two
factors are. -/
theorem isFredholm_floerConformalSobolevOperator_prodL2_iff (hU : MeasurableSet U)
    (hJ₁ : ∀ z ∈ U, DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : ∀ z ∈ U, DifferentiableAt ℝ (J₂ z) (u₂ z))
    (hKs₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₂ z) (u₂ z))
    (hKt₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : ∀ z ∈ U, DifferentiableAt ℝ u₁ z)
    (hu₂ : ∀ z ∈ U, DifferentiableAt ℝ u₂ z)
    (hM₁ : MemLp (ω₁.floerConformalJetCoeff ρ J₁ Ks₁ Kt₁ u₁) ∞ (volume.restrict U))
    (hM₂ : MemLp (ω₂.floerConformalJetCoeff ρ J₂ Ks₂ Kt₂ u₂) ∞ (volume.restrict U)) :
    ((ω₁.prodL2 ω₂).floerConformalSobolevOperator U ρ
        (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z))).IsFredholm ↔
      (ω₁.floerConformalSobolevOperator U ρ J₁ Ks₁ Kt₁ u₁).IsFredholm ∧
        (ω₂.floerConformalSobolevOperator U ρ J₂ Ks₂ Kt₂ u₂).IsFredholm := by
  simp only [floerConformalSobolevOperator_def]
  exact ConformalSobolev.isFredholm_jetOperator_comp_subtypeL_iff_of_withLpProd hM₁ hM₂
    (ae_floerConformalJetCoeff_prodL2 hU hJ₁ hJ₂ hKs₁ hKs₂ hKt₁ hKt₂ hu₁ hu₂)

/-- *The index of the linearized Floer operator of split data is the sum of the indices of its
blocks.* On a measurable domain {lean}`U` along which the maps and structures are differentiable and
the Hamiltonians are $`C^2`, if the realizations on $`W^{1,2}_0` of the linearized Floer operators
of the two factors are Fredholm with essentially bounded coefficient fields, the index of the
realization on $`W^{1,2}_0(U, \operatorname{WithLp}(2, V_1 \times V_2))` of the linearized Floer
operator of the split data is the sum of their indices. -/
theorem index_floerConformalSobolevOperator_prodL2 (hU : MeasurableSet U)
    (hJ₁ : ∀ z ∈ U, DifferentiableAt ℝ (J₁ z) (u₁ z))
    (hJ₂ : ∀ z ∈ U, DifferentiableAt ℝ (J₂ z) (u₂ z))
    (hKs₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₁ z) (u₁ z))
    (hKs₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Ks₂ z) (u₂ z))
    (hKt₁ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₁ z) (u₁ z))
    (hKt₂ : ∀ z ∈ U, ContDiffAt ℝ 2 (Kt₂ z) (u₂ z)) (hu₁ : ∀ z ∈ U, DifferentiableAt ℝ u₁ z)
    (hu₂ : ∀ z ∈ U, DifferentiableAt ℝ u₂ z)
    (hM₁ : MemLp (ω₁.floerConformalJetCoeff ρ J₁ Ks₁ Kt₁ u₁) ∞ (volume.restrict U))
    (hM₂ : MemLp (ω₂.floerConformalJetCoeff ρ J₂ Ks₂ Kt₂ u₂) ∞ (volume.restrict U))
    (h₁ : (ω₁.floerConformalSobolevOperator U ρ J₁ Ks₁ Kt₁ u₁).IsFredholm)
    (h₂ : (ω₂.floerConformalSobolevOperator U ρ J₂ Ks₂ Kt₂ u₂).IsFredholm) :
    ((ω₁.prodL2 ω₂).floerConformalSobolevOperator U ρ
        (fun z p ↦ (J₁ z p.fst).withLpProdMap 2 (J₂ z p.snd))
        (fun z p ↦ Ks₁ z p.fst + Ks₂ z p.snd) (fun z p ↦ Kt₁ z p.fst + Kt₂ z p.snd)
        (fun z ↦ WithLp.toLp 2 (u₁ z, u₂ z))).index =
      (ω₁.floerConformalSobolevOperator U ρ J₁ Ks₁ Kt₁ u₁).index +
        (ω₂.floerConformalSobolevOperator U ρ J₂ Ks₂ Kt₂ u₂).index := by
  simp only [floerConformalSobolevOperator_def] at h₁ h₂ ⊢
  exact ConformalSobolev.index_jetOperator_comp_subtypeL_of_withLpProd hM₁ hM₂
    (ae_floerConformalJetCoeff_prodL2 hU hJ₁ hJ₂ hKs₁ hKs₂ hKt₁ hKt₂ hu₁ hu₂) h₁ h₂

end TauCeti.SymplecticForm
