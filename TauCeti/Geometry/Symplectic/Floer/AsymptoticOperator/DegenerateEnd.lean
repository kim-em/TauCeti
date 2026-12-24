/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.ContinuousPath
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.Sobolev.Circle.LinearODE.Eigenbasis
import scripts.DocRoles

set_option doc.verso true

/-!
# Exponential weights at degenerate ends

Let $`F` be a finite-dimensional complex inner product space with its symplectic form
$`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle` and complex structure $`J_0 = i`, and
let $`S` be a continuous path of loops of period one of real-linear maps of $`F`, from $`S_-` at
$`-\infty` to $`S_+` at $`\infty`, where $`S\pm` are loops of infinitesimally symplectic maps. The
linearized Floer operator along a cylinder, read in a unitary trivialization, is the trajectory
operator

$`u \mapsto (\iota \circ u)' + A(s) u`,  $`A(s) = J_0 (d/dt - S(s))`,

from $`L^2(\mathbb{R}, H^1(S^1, F)) \cap W^{1,2}(\mathbb{R}, H^0(S^1, F))` to
$`L^2(\mathbb{R}, H^0(S^1, F))` ({name}`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`). When
the ends are nondegenerate, so that the asymptotic operators $`A\pm = J_0 (d/dt - S\pm)` are
invertible, its index is $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`
({name}`TauCeti.Floer.index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub`). At a
degenerate end, where $`A\pm` has a kernel, the unweighted operator is not Fredholm, and the
operator is realized instead on exponentially weighted spaces. Conjugating by a weight $`e^w` with
slope $`\lambda = w'` replaces $`A(s)` by $`A(s) - \lambda(s) \iota`, which is the asymptotic
operator of the loop $`S(s) - \lambda(s) J_0`
({name}`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`).

This file computes the index of these weighted realizations. All names below are in the namespace
TauCeti.Floer.

* *The weighted index.* If the slope $`\lambda` tends to $`c_-` at $`-\infty` and to $`c_+` at
  $`\infty`, with $`A\pm - c\pm \iota` invertible, the index of
  $`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \iota) u` is
  $`\operatorname{CZ}(\Psi_{+, c_+}) - \operatorname{CZ}(\Psi_{-, c_-})`, where $`\Psi_{\pm, c}` is
  the propagator of $`\zeta' = ({S_\pm}_t - c J_0) \zeta` on $`[0, 1]`
  ({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub)}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`).
  Writing $`\operatorname{CZ}(A - c)` for $`\operatorname{CZ}(\Psi_c)`, the index is
  $`\operatorname{CZ}(A_+ - c_+) - \operatorname{CZ}(A_- - c_-)`: the Conley–Zehnder indices of the
  two ends are read at the shifted asymptotic operators. The ends may be degenerate; only the
  shifted ends need to be invertible.
* *Crossing eigenvalues.* Moving the limits of the slope from $`c\pm` to $`c\pm'` changes the index
  by the signed number of eigenvalues of $`A_-` from $`c_-` to $`c_-'` plus that of $`A_+` from
  $`c_+'` to $`c_+`, counted with multiplicity
  ({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`).
  All the comparisons below are special cases.
* *Decay and growth.* Every asymptotic operator has a spectral gap around $`0`
  ({name (scope := "TauCeti.Analysis.Sobolev.Circle.LinearODE.SelfAdjoint")}`TauCeti.CircleSobolev.exists_pos_forall_isInvertible_I_smul_loopOperator_sub_smul`).
  For $`\varepsilon_- > 0` inside the gap of $`A_-` and $`\varepsilon_+ > 0` inside the gap of
  $`A_+`, a decay weight on the negative tail has slope tending to $`-\varepsilon_-` at $`-\infty`
  and a growth weight $`\varepsilon_-`; on the positive tail a decay weight has slope tending to
  $`\varepsilon_+` at $`\infty` and a growth weight $`-\varepsilon_+`. So the realization with decay
  at both ends has index
  $`\operatorname{CZ}(A_+ - \varepsilon_+) - \operatorname{CZ}(A_- + \varepsilon_-)`, and the one
  with growth at both ends
  $`\operatorname{CZ}(A_+ + \varepsilon_+) - \operatorname{CZ}(A_- - \varepsilon_-)`. Imposing decay
  instead of growth on one tail lowers the index by the degeneracy of that end, the dimension of the
  fixed space of the return map $`\Psi\pm(1)` of $`\zeta' = {S_\pm}_t \zeta`
  ({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`,
  {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`),
  and imposing it on both tails lowers it by the sum of the two degeneracies
  ({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`);
  a nondegenerate end contributes $`0`. The index does not change as the limits of the slope move
  without crossing an eigenvalue of the ends
  ({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible)}`index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`),
  so no index depends on the choice of $`\varepsilon\pm` in the gaps.

These are the index comparisons at degenerate ends of Lee's bifurcation analysis of Floer–Novikov
torsion. Put $`\nu(A) = c - \operatorname{CZ}(A)` for a reference constant $`c`, and
$`\operatorname{ind}_+ = \nu(A - \varepsilon)`, $`\operatorname{ind}_- = \nu(A + \varepsilon)` at an
end. The scalar crossing
({name (full := TauCeti.Floer.conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace)}`conleyZehnderIndex_sub_conleyZehnderIndex_eq_neg_finrank_eigenspace`)
gives $`\operatorname{ind}_+ - \operatorname{ind}_- = \dim \ker A`. The growth index is the upper
relative index $`\operatorname{ind}_+(x_-) - \operatorname{ind}_-(x_+)` of the ends $`x_-` at
$`-\infty` and $`x_+` at $`\infty`, and the decay index is
$`\operatorname{ind}_-(x_-) - \operatorname{ind}_+(x_+)`, the upper relative index minus the
degeneracies of the ends. Decay on a selected tail changes the index of that end from
$`\operatorname{ind}_+` to $`\operatorname{ind}_-` at $`-\infty`, or from $`\operatorname{ind}_-` to
$`\operatorname{ind}_+` at $`\infty`. In particular, decay on a degenerate tail strictly lowers the
index
({forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index`,
{forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot`,
{forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`),
so when the upper relative index is at most $`1` the quotient by the free translation of the
cylinder has negative expected dimension. Turning this into the emptiness of a space of trajectories
needs transversality, which is not part of these statements.

## Main results

* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub)}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`:
  the index of the weighted trajectory operator is the Conley–Zehnder difference of the shifted
  ends.
* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum)}`index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum`:
  moving the limits of the slope changes the index by the signed numbers of eigenvalues of the ends
  that are crossed.
* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible)}`index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible`:
  the weighted index does not depend on the weights within the spectral gaps of the ends.
* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`,
  {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`:
  decay on one tail lowers the index by the degeneracy of that end.
* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank)}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`:
  decay weights at both ends lower the index of growth weights by the degeneracies of the ends.
* {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot`,
  {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`,
  {forward (full := TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_lt_index)}`index_familyDomainTrajectoryOperator_sub_smul_lt_index`:
  decay on a degenerate tail strictly lowers the index.

## References

* J. Robbin and D. Salamon, _The spectral flow and the Maslov index_, Bull. London Math. Soc.
  *27* (1995), 1–33, §4.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. *7* (1999), 143–229, Lecture 2 (exponential weights at the ends).
* R. B. Lockhart and R. C. McOwen, _Elliptic differential operators on noncompact manifolds_,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) *12* (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic
  eigenspace).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, arXiv:math/0111313, §§5–6, and _II_, arXiv:math/0505013 (degenerate ends at birth–death
  points and the index bookkeeping of the bifurcation analysis).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Floer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

local notation "μ₀" => (MeasureTheory.volume.restrict ((⊤ : TopologicalSpace.Opens ℝ) : Set ℝ))

/-- The complex structure `J₀ = i` of `F` as a continuous real-linear map. -/
local notation "J₀" =>
  LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.toLinearMap (AlmostComplexStructure.ofComplexModule F))

/-- The constant loop `J₀ = i • id`. -/
local notation "K₀" =>
  ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F)

/-- *The index of a weighted trajectory operator is the Conley–Zehnder difference of the shifted
ends.* Let {lean}`S` be a continuous path of loops of period one of real-linear maps of {lean}`F`,
converging to $`S_-` at $`-\infty` and to $`S_+` at $`\infty`, where $`S\pm` are loops of
infinitesimally symplectic maps for $`\omega_0 = \operatorname{Im} \langle \cdot, \cdot \rangle`,
and let $`\lambda` be a continuous slope with limits $`c_-` at $`-\infty` and $`c_+` at $`\infty` at
which the shifts $`A\pm - c\pm \iota` of the asymptotic operators $`A\pm = J_0 (d/dt - S\pm)` are
invertible. Then the trajectory operator $`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \iota) u`
of $`A(s) = J_0 (d/dt - S(s))` has index $`\operatorname{CZ}(\Psi_+) - \operatorname{CZ}(\Psi_-)`,
where $`\Psi\pm` are the propagators of $`\zeta' = ({S_\pm}_t - c_\pm J_0) \zeta` on $`[0, 1]`.

This is the index of the linearized Floer operator conjugated by a weight of slope $`\lambda`; the
ends $`A\pm` themselves may be degenerate. -/
theorem index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hSc : Continuous S)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S atBot (𝓝 Sm))
    (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam : ℝ → ℝ} (hlam : Continuous lam) {cbot ctop : ℝ}
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    {B₀ B₁ : F →L[ℝ] F} (Ψ₀ : Path 1 B₀) (Ψ₁ : Path 1 B₁)
    (hΨ₀ : ∀ t u v, imInnerSymplecticForm F (Ψ₀ t u) (Ψ₀ t v) = imInnerSymplecticForm F u v)
    (hΨ₁ : ∀ t u v, imInnerSymplecticForm F (Ψ₁ t u) (Ψ₁ t v) = imInnerSymplecticForm F u v)
    (h₀ : ∀ t : unitInterval, Ψ₀ t = dysonSeriesLeft (fun r : ℝ ↦ Sm r - cbot • J₀) t)
    (h₁ : ∀ t : unitInterval, Ψ₁ t = dysonSeriesLeft (fun r : ℝ ↦ Sp r - ctop • J₀) t) :
    ((WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψ₁ hΨ₁ -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψ₀ hΨ₀ := by
  -- The weighted operators are the asymptotic operators of the path of loops `S - λ K₀`.
  have hAL' : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s - lam s • K₀) :=
    hAL.mono fun s hs ↦ hs.trans (CircleSobolev.I_smul_loopOperator_sub_smul_const_I 1 _ _).symm
  -- Invertibility of the shifted ends is the absence of fixed vectors of their return maps.
  have hfix {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {c : ℝ}
      (h : (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
      ¬ End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ (S' - c • K₀) r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 := by
    rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I] at h
    exact isInvertible_I_smul_loopOperator_iff_not_hasEigenvalue.1 h
  exact index_familyDomainTrajectoryOperator_eq_conleyZehnderIndex_sub
    (hSc.sub (hlam.smul continuous_const)) (hbot.sub (hlbot.smul_const _))
    (htop.sub (hltop.smul_const _)) (CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 hSm cbot)
    (CircleSobolev.im_inner_sub_smul_const_I_add_eq_zero 1 hSp ctop) (hfix hm) (hfix hp) hAL' Ψ₀
    Ψ₁ hΨ₀ hΨ₁ (fun t ↦ by rw [h₀, coe_sub_smul_const_I]) (fun t ↦ by rw [h₁, coe_sub_smul_const_I])

section Weights

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}

/-- *The weight-crossing formula for a path of loops.* In the setting of
{name}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let $`\lambda` and $`\lambda'` be continuous slopes with limits $`c_-, c_-'` at $`-\infty` and
$`c_+, c_+'` at $`\infty`, at which the shifts $`A_- - c_- \iota`, $`A_- - c_-' \iota`,
$`A_+ - c_+ \iota` and $`A_+ - c_+' \iota` of the asymptotic operators of the ends are invertible.
Then the index of $`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \iota) u` is that of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \iota) u` plus the signed number of eigenvalues of
$`A_-` crossed from $`c_-` to $`c_-'` and the signed number of eigenvalues of $`A_+` crossed from
$`c_+'` to $`c_+`, counted with multiplicity. This is the Lockhart–McOwen change of index across
arbitrary weights; the ends may be degenerate and the crossed eigenvalues need not be $`0`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    (hm' : (I • CircleSobolev.loopOperator 1 Sm - cbot' • ι).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    (hp' : (I • CircleSobolev.loopOperator 1 Sp - ctop' • ι).IsInvertible)
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index +
        (∑ᶠ c ∈ Ioo cbot cbot',
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo cbot' cbot,
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - c • ι).ker : ℤ)) +
        (∑ᶠ c ∈ Ioo ctop' ctop,
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - c • ι).ker : ℤ) -
          ∑ᶠ c ∈ Ioo ctop ctop',
            (finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - c • ι).ker : ℤ)) :=
  WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum
    (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
    (CircleSobolev.exists_norm_I_smul_loopOperator_sub_apply_le 1 Sm Sp)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
    (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
    (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp) hlam
    hlam' hlbot hlbot' hltop hltop' hm hm' hp hp' hAL hAL'

/-- *The weighted index is constant within the spectral gaps.* In the setting of
{name}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let $`\lambda` and $`\lambda'` be continuous slopes whose limits $`c_-, c_-'` at $`-\infty` and
$`c_+, c_+'` at $`\infty` are such that every shift $`A_- - c \iota` with $`c` between $`c_-` and
$`c_-'`, and every shift $`A_+ - c \iota` with $`c` between $`c_+` and $`c_+'`, is invertible. Then
the trajectory operators of $`A(s) - \lambda(s) \iota` and $`A(s) - \lambda'(s) \iota` have the same
index. In particular the index of a decay or growth realization at degenerate ends does not depend
on the choice of the weight inside the spectral gaps. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_of_forall_isInvertible
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    {cbot cbot' ctop ctop' : ℝ} (hlbot : Tendsto lam atBot (𝓝 cbot))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot')) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hltop' : Tendsto lam' atTop (𝓝 ctop'))
    (hgapm : ∀ c ∈ uIcc cbot cbot', (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ uIcc ctop ctop', (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- No eigenvalue lies strictly between the limits at either end, in either order.
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop hSm hSp
      hlam hlam' hlbot hlbot' hltop hltop' (hgapm cbot left_mem_uIcc) (hgapm cbot' right_mem_uIcc)
      (hgapp ctop left_mem_uIcc) (hgapp ctop' right_mem_uIcc) hAL hAL',
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapm).1,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapm).2,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapp).1,
    (ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_zero_and_eq_zero hgapp).2]
  simp

/-- The kernel of the asymptotic operator of a loop is the space of fixed vectors of its return
map. -/
private theorem finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace
    (S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)) :
    finrank ℝ (I • CircleSobolev.loopOperator 1 S' - (0 : ℝ) • ι).ker =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ S' r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) := by
  rw [finrank_ker_I_smul_loopOperator_sub_smul_eq_finrank_eigenspace, ← coe_sub_smul_const_I,
    zero_smul ℝ K₀, sub_zero]

/-- Between $`-\varepsilon` and {lean}`ε` the only possible eigenvalue of an asymptotic operator is
$`0`, of multiplicity the degeneracy of the end. -/
private theorem finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace
    {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
    ∑ᶠ c ∈ Ioo (-ε) ε, (finrank ℝ (I • CircleSobolev.loopOperator 1 S' - c • ι).ker : ℤ) =
      finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ S' r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) := by
  rw [ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.2 hε, hε⟩) fun c hc hne ↦
        LinearMap.ker_eq_bot.2 (hgap c (Ioo_subset_Icc_self hc) hne).injective,
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- Inside a spectral gap $`(-\varepsilon, 0) \cup (0, \varepsilon)` the shifts by {lean}`ε` and
$`-\varepsilon` are invertible. -/
private theorem isInvertible_sub_smul_and_isInvertible_neg_sub_smul
    {S' : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ c ∈ Icc (-ε) ε, c ≠ 0 → (I • CircleSobolev.loopOperator 1 S' - c • ι).IsInvertible) :
    (I • CircleSobolev.loopOperator 1 S' - ε • ι).IsInvertible ∧
      (I • CircleSobolev.loopOperator 1 S' - (-ε) • ι).IsInvertible :=
  ⟨hgap _ (right_mem_Icc.2 (neg_le_self hε.le)) hε.ne',
    hgap _ (left_mem_Icc.2 (neg_le_self hε.le)) (neg_ne_zero.2 hε.ne')⟩

/-- *Decay at $`-\infty` lowers the index by the degeneracy of the negative end.* In the setting of
{name}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let $`\varepsilon_- > 0` be such that every shift $`A_- - c \iota` with $`0 < |c| \le \varepsilon_-`
is invertible, and let $`\lambda` and $`\lambda'` be continuous slopes with the same limit $`c_+` at
$`\infty`, at which $`A_+ - c_+ \iota` is invertible. Let $`\lambda` tend to $`\varepsilon_-` at
$`-\infty`, a growth weight on the negative tail, and $`\lambda'` to $`-\varepsilon_-`, a decay
weight $`e^{\varepsilon_- |s|}` on that tail. Then the index of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \iota) u` is that of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \iota) u` minus the dimension of the space of
fixed vectors of the return map $`\Psi_-(1)` of $`\zeta' = {S_-}_t \zeta`, the degeneracy of the
negative end. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm : ℝ} (hεm : 0 < εm)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    {ctop : ℝ} (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
      (CircleSobolev.exists_norm_I_smul_loopOperator_sub_apply_le 1 Sm Sp)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
      (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)
      hlam hlam' hlbot hlbot' hltop hltop' (c := 0) ⟨neg_lt_zero.2 hεm, hεm⟩ hgapm hp hAL hAL',
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- *Decay at $`\infty` lowers the index by the degeneracy of the positive end.* In the setting of
{name}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let $`\varepsilon_+ > 0` be such that every shift $`A_+ - c \iota` with $`0 < |c| \le \varepsilon_+`
is invertible, and let $`\lambda` and $`\lambda'` be continuous slopes with the same limit $`c_-` at
$`-\infty`, at which $`A_- - c_- \iota` is invertible. Let $`\lambda` tend to $`-\varepsilon_+` at
$`\infty`, a growth weight on the positive tail, and $`\lambda'` to $`\varepsilon_+`, a decay weight
$`e^{\varepsilon_+ |s|}` on that tail. Then the index of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \iota) u` is that of
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda(s) \iota) u` minus the dimension of the space of
fixed vectors of the return map $`\Psi_+(1)` of $`\zeta' = {S_+}_t \zeta`, the degeneracy of the
positive end. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εp : ℝ} (hεp : 0 < εp)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {cbot : ℝ} (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot)) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  rw [WeakDerivStep.index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sm hSm)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 Sp hSp)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 hbot)
      (CircleSobolev.tendsto_I_smul_loopOperator 1 htop)
      (CircleSobolev.forall_exists_ae_norm_I_smul_loopOperator_sub_apply_le 1 hSc hbot htop Sp)
      hlam hlam' hlbot hlbot' hltop hltop' hm (c := 0) ⟨neg_lt_zero.2 hεp, hεp⟩ hgapp hAL hAL',
    finrank_ker_I_smul_loopOperator_sub_zero_smul_eq_finrank_eigenspace]

/-- *Decay weights at both ends lower the index by the degeneracies of the ends.* In the setting of
{name}`index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub`,
let $`\varepsilon_-, \varepsilon_+ > 0` be such that every shift $`A_- - c \iota` with
$`0 < |c| \le \varepsilon_-`, and every shift $`A_+ - c \iota` with $`0 < |c| \le \varepsilon_+`, is
invertible. Let $`\lambda` be a growth slope, with limits $`\varepsilon_-` at $`-\infty` and
$`-\varepsilon_+` at $`\infty`, and $`\lambda'` a decay slope, with limits $`-\varepsilon_-` at
$`-\infty` and $`\varepsilon_+` at $`\infty`. Then the index of the decay realization
$`u \mapsto (\iota \circ u)' + (A(s) - \lambda'(s) \iota) u` is the index of the growth realization
minus the dimensions of the spaces of fixed vectors of the return maps $`\Psi\pm(1)` of the
propagators of $`\zeta' = {S_\pm}_t \zeta`: the degeneracies of the two ends. A nondegenerate end
contributes $`0`, and an end whose asymptotic operator has a one-dimensional kernel, as at a
birth–death point, contributes $`1`. For decay at one end only, see
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot` and
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm εp : ℝ} (hεm : 0 < εm)
    (hεp : 0 < εp)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) -
        finrank ℝ (End.eigenspace ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) 1) := by
  have hm := isInvertible_sub_smul_and_isInvertible_neg_sub_smul hεm hgapm
  have hp := isInvertible_sub_smul_and_isInvertible_neg_sub_smul hεp hgapp
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop hSm hSp
      hlam hlam' hlbot hlbot' hltop hltop' hm.1 hm.2 hp.2 hp.1 hAL hAL',
    Ioo_eq_empty_of_le (neg_le_self hεm.le), Ioo_eq_empty_of_le (neg_le_self hεp.le),
    finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace hεm hgapm,
    finsum_mem_Ioo_finrank_ker_eq_finrank_eigenspace hεp hgapp]
  simp only [finsum_mem_empty]
  ring

/-- *Decay at a degenerate negative end strictly lowers the index.* In the setting of
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot`, if the negative end is
degenerate, then imposing decay on the negative tail strictly lowers the index. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm : ℝ} (hεm : 0 < εm)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    {ctop : ℝ} (hp : (I • CircleSobolev.loopOperator 1 Sp - ctop • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 ctop))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 ctop))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atBot hSc hbot htop hSm hSp hεm
    hgapm hp hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 hdeg)
  omega

/-- *Decay at a degenerate positive end strictly lowers the index.* In the setting of
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop`, if the positive end is
degenerate, then imposing decay on the positive tail strictly lowers the index. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop
    (hSc : Continuous S) (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εp : ℝ} (hεp : 0 < εp)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {cbot : ℝ} (hm : (I • CircleSobolev.loopOperator 1 Sm - cbot • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 cbot)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 cbot)) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_atTop hSc hbot htop hSm hSp hεp
    hgapp hm hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 hdeg)
  omega

/-- *At a degenerate end, decay weights strictly lower the index.* In the setting of
{name}`index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank`, if at least one
end is degenerate, then the decay realization has smaller index than the growth realization. So if
the growth index is at most $`1`, the quotient of the decay realization by the free translation of
the cylinder, of expected dimension the index minus $`1`, has negative expected dimension. This is
the index count behind the absence of trajectories with strong exponential decay at their degenerate
ends in this index window; the absence itself needs transversality, which is not part of this
statement. For decay at one end only, see
{name}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atBot` and
{name}`index_familyDomainTrajectoryOperator_sub_smul_lt_index_atTop`. -/
theorem index_familyDomainTrajectoryOperator_sub_smul_lt_index (hSc : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    (hSm : ∀ t v w, (⟪Sm t v, w⟫_ℂ).im + (⟪v, Sm t w⟫_ℂ).im = 0)
    (hSp : ∀ t v w, (⟪Sp t v, w⟫_ℂ).im + (⟪v, Sp t w⟫_ℂ).im = 0) {εm εp : ℝ} (hεm : 0 < εm)
    (hεp : 0 < εp)
    (hgapm : ∀ c ∈ Icc (-εm) εm, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sm - c • ι).IsInvertible)
    (hgapp : ∀ c ∈ Icc (-εp) εp, c ≠ 0 → (I • CircleSobolev.loopOperator 1 Sp - c • ι).IsInvertible)
    {lam lam' : ℝ → ℝ} (hlam : Continuous lam) (hlam' : Continuous lam')
    (hlbot : Tendsto lam atBot (𝓝 εm)) (hltop : Tendsto lam atTop (𝓝 (-εp)))
    (hlbot' : Tendsto lam' atBot (𝓝 (-εm))) (hltop' : Tendsto lam' atTop (𝓝 εp))
    {AL AL' : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι)
    (hAL' : AL' =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam' s • ι)
    (hdeg : End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sm r) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) 1 ∨
      End.HasEigenvalue ((dysonSeriesLeft (fun r : ℝ ↦ Sp r) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1) :
    (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL').index <
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  rw [index_familyDomainTrajectoryOperator_sub_smul_eq_sub_finrank_sub_finrank hSc hbot htop hSm
    hSp hεm hεp hgapm hgapp hlam hlam' hlbot hltop hlbot' hltop' hAL hAL']
  rcases hdeg with h | h
  · have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 h)
    omega
  · have := Submodule.one_le_finrank_iff.2 (End.hasEigenvalue_iff.1 h)
    omega

end Weights

end TauCeti.Floer
