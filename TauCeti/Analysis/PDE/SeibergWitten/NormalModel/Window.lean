/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse
public import TauCeti.Analysis.PDE.Vortex.Divisor.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# The frozen normal model over a window of divisors

Near a pseudoholomorphic curve, Taubes's rescaled large-parameter Seiberg–Witten solutions are
modelled on $`\mathbb{C}_{\mathrm{base}} \times \mathbb{C}_{\mathrm{normal}}` by a plane vortex in
the normal factor, whose divisor moves along the curve. At a vortex $`x` with $`L^\infty` class $`a`
and a base frequency $`\xi \in \mathbb{C}` the frozen normal model is the bounded operator
({name}`TauCeti.SeibergWitten.sobolevFrequencyNormalModel`)

$`T_{\xi}(u, v) = (L_x(u) - b_N(\xi) v, L_x^*(v) + b_P(\xi) u) : H^1(\mathbb{C})^4 \times H^1(\mathbb{C})^4 \to L^2 \oplus_2 L^2`,

where $`L_x` is the gauge-fixed vortex operator. This file follows it, its complementary inverse at
frequency zero and its inverse at nonzero frequencies along the vortices of a moving divisor. The
vortices are those of families of monic polynomials ({name}`TauCeti.Vortex.polynomialVortexLp`),
such as the polynomials $`P_c` with lower coefficients $`c \in \mathbb{C}^m`, the symmetric
coordinates of the divisor space $`\operatorname{Sym}^m \mathbb{C}`, collisions of zeros included.
At the vortex of a monic polynomial of positive degree the model is invertible at every nonzero
frequency
({forward}`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp`).

At frequency zero the model has kernel $`\ker L_x \times 0` and cokernel $`0 \times K`, where $`K`
is the space of values of the kernel of $`L_x`, and the complementary inverse
$`G f = (Q f_1, R f_2)` ({name}`TauCeti.SeibergWitten.sobolevNormalModelComplementaryInverse`)
inverts it up to the two slow projections; see
{module}`TauCeti.Analysis.PDE.SeibergWitten.NormalModel.CompressedInverse`.

*Smoothness along the divisor.* The model is a smooth function of the $`L^\infty` class of the
vortex and of the frequency ({name}`TauCeti.SeibergWitten.contDiff_sobolevFrequencyNormalModel`).
Along a family of monic polynomials of a fixed degree $`m \ge 1` with $`C^n` coefficients, the
complementary inverse is $`C^n` in the parameter
({forward}`TauCeti.SeibergWitten.contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp`),
and the inverse of the model at nonzero frequencies is $`C^n` jointly in the parameter and the
frequency
({forward}`TauCeti.SeibergWitten.contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp`).
For $`P = P_c` the parameter is the divisor coordinate $`c`.

*Uniform fast estimates over a window.* At a vortex,
$`\|u - \pi u\|_{H^1} \le \|Q\| \|T_{\xi} (u, v)\|` and $`\|v\|_{H^1} \le \|R\| \|T_{\xi} (u, v)\|`
for every frequency, where $`\pi` is the projection of $`H^1(\mathbb{C})^4` onto $`\ker L_x` along
its $`L^2`-orthogonal complement
({name}`TauCeti.SeibergWitten.norm_sub_orthogonalKerProjection_le_and_norm_le`). Along a family of
monic polynomials with continuous coefficients, $`Q` and $`R` depend continuously on the parameter
({name}`TauCeti.Vortex.continuous_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp`,
{name}`TauCeti.Vortex.continuous_orthogonalLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp`),
so one constant serves every frequency and every parameter of a compact set: for $`P = P_c`, every
divisor of a compact window, collisions included
({forward (full := TauCeti.SeibergWitten.exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact)}`exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact`).
So the fast part of the inverse of the model is bounded uniformly over the window and over all
nonzero frequencies
({forward (full := TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact)}`exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact`),
while its slow part is exactly $`\xi^{-1}` on the slow block
({name}`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`).

## Main results

* {forward}`TauCeti.SeibergWitten.isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp`: the
  model at the vortex of a monic polynomial of positive degree is invertible at nonzero frequencies.
* {forward}`TauCeti.SeibergWitten.contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp`,
  {forward}`TauCeti.SeibergWitten.contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp`:
  smoothness along the divisor.
* {forward (full := TauCeti.SeibergWitten.exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact)}`exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact`,
  {forward (full := TauCeti.SeibergWitten.exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact)}`exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact`:
  the fast estimates of the model and of its inverse, uniformly over a compact window of divisors
  and over all frequencies.

## References

* C. H. Taubes, _Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions_,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace TauCeti.SeibergWitten

local notation "μ⊤" => Measure.restrict (volume : Measure ℂ) ((⊤ : Opens ℂ) : Set ℂ)

local notation "H¹" => Fin 4 → W1p (volume : Measure ℂ) ⊤ 2

local notation "L²" => Lp (EuclideanSpace ℝ (Fin 4)) 2 μ⊤

/-! ### The vortices of a moving divisor -/

section Polynomial

variable {P : Polynomial ℂ}

/-- *The model at a polynomial vortex is invertible.* At the vortex of a monic polynomial of
positive degree, the frozen normal model is invertible at every nonzero frequency. -/
theorem isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hP : P.Monic)
    (hm : 0 < P.natDegree) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (sobolevFrequencyNormalModel (Vortex.polynomialVortexLp P) ξ).IsInvertible := by
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec hP hm
  exact isInvertible_sobolevFrequencyNormalModel ξ hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq P) hξ

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : X → Polynomial ℂ} {m : ℕ}
  {n : ℕ∞}

/-- *The frozen normal model along a moving divisor.* For a family of monic polynomials of a fixed
degree {lean}`m` whose coefficients are $`C^n` functions of a parameter, the frozen normal model at
their vortices is a $`C^n` function of the parameter and the frequency, in operator norm. -/
theorem contDiff_sobolevFrequencyNormalModel_polynomialVortexLp (hmonic : ∀ x, (P x).Monic)
    (hdeg : ∀ x, (P x).natDegree = m) (hcoeff : ∀ k, ContDiff ℝ n fun x ↦ (P x).coeff k) :
    ContDiff ℝ n fun p : X × ℂ ↦
      sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P p.1)) p.2 :=
  contDiff_sobolevFrequencyNormalModel.comp
    (((Vortex.contDiff_polynomialVortexLp hmonic hdeg hcoeff).comp contDiff_fst).prodMk
      contDiff_snd)

variable (hm : 0 < m) (hmonic : ∀ x, (P x).Monic) (hdeg : ∀ x, (P x).natDegree = m)
  (hcoeff : ∀ k, ContDiff ℝ n fun x ↦ (P x).coeff k)
include hm hmonic hdeg hcoeff

/-- *Smoothness of the complementary inverses along the vortex family.* For a family of monic
polynomials of a fixed degree $`m \ge 1` whose coefficients are $`C^n` functions of a parameter, the
complementary inverse $`G = (Q, R)` of the frozen normal model at frequency zero is a $`C^n`
function of the parameter, in operator norm. For $`P = P_c` it is smooth in the symmetric
coordinates $`c \in \mathbb{C}^m` of the divisor, collisions of zeros included. -/
theorem contDiff_sobolevNormalModelComplementaryInverse_polynomialVortexLp :
    ContDiff ℝ n fun x ↦
      sobolevNormalModelComplementaryInverse (Vortex.polynomialVortexLp (P x)) := by
  have h := ((ContinuousLinearMap.prodMapL ℝ L² H¹ L² H¹).contDiff.comp
    ((Vortex.contDiff_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp hm
      hmonic hdeg hcoeff).prodMk
      (Vortex.contDiff_orthogonalLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp hm
        hmonic hdeg hcoeff))).clm_comp
    (contDiff_const (c := (WithLp.prodContinuousLinearEquiv 2 ℝ L² L²).toContinuousLinearMap))
  convert h using 1
  ext1 x
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [sobolevNormalModelComplementaryInverse_apply]
  simp [Prod.map_def]

/-- *Smoothness of the inverse of the frozen normal model along the vortex family.* For a family
of monic polynomials of a fixed degree $`m \ge 1` whose coefficients are $`C^n` functions of a
parameter, the inverse of the frozen normal model at their vortices is a $`C^n` function of the
parameter and of the frequency, on the nonzero frequencies, in operator norm. -/
theorem contDiffOn_inverse_sobolevFrequencyNormalModel_polynomialVortexLp :
    ContDiffOn ℝ n (fun p : X × ℂ ↦
        (sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P p.1)) p.2).inverse)
      {p | p.2 ≠ 0} := by
  intro p hp
  obtain ⟨e, he⟩ := isInvertible_sobolevFrequencyNormalModel_polynomialVortexLp (hmonic p.1)
    ((hdeg p.1).symm ▸ hm) hp
  refine ContDiffAt.contDiffWithinAt ?_
  have h := contDiffAt_map_inverse (n := n) e
  rw [he] at h
  exact h.comp p (contDiff_sobolevFrequencyNormalModel_polynomialVortexLp hmonic hdeg
    hcoeff).contDiffAt

end Polynomial

/-! ### Uniform fast estimates over a compact window of divisors -/

section Window

variable {Y : Type*} [TopologicalSpace Y] {P : Y → Polynomial ℂ} {m : ℕ} (hm : 0 < m)
  (hmonic : ∀ y, (P y).Monic) (hdeg : ∀ y, (P y).natDegree = m)
  (hcoeff : ∀ k, Continuous fun y ↦ (P y).coeff k) {K : Set Y} (hK : IsCompact K)
include hm hmonic hdeg hcoeff hK

/-- *The fast estimates of the frozen normal model, uniformly over a window of divisors.* For a
family of monic polynomials $`P(y)` of a fixed degree $`m \ge 1` whose coefficients depend
continuously on $`y`, and a compact set {lean}`K` of parameters, there is one constant $`C` such
that, at the vortex of $`P(y)` for every $`y \in K`, every frequency $`\xi` and every pair
$`(u, v)`, $`\|u - \pi u\|_{H^1} \le C \|T_{\xi} (u, v)\|` and
$`\|v\|_{H^1} \le C \|T_{\xi} (u, v)\|`, where $`\pi` is the projection onto the kernel of
$`L_{P y}` along its $`L^2`-orthogonal complement. For $`P = P_c` and a compact set of coefficient
tuples $`c \in \mathbb{C}^m`, this is a compact window of divisors, collisions of zeros included. -/
theorem exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ (ξ : ℂ) (w : H¹ × H¹),
      ‖w.1 - ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
          (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y))) w.1‖ ≤
        C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ ∧
      ‖w.2‖ ≤ C * ‖sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ w‖ := by
  -- The right inverses of `L_{P y}` and the left inverses of `L_{P y}*` depend continuously on
  -- `y`, so they are bounded on `K`.
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (E := L² →L[ℝ] H¹)
    (Vortex.continuous_orthogonalRightInverse_sobolevGaugeFixedOperator_polynomialVortexLp hm
      hmonic hdeg hcoeff).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (E := L² →L[ℝ] H¹)
    (Vortex.continuous_orthogonalLeftInverse_sobolevGaugeFixedAdjoint_polynomialVortexLp hm
      hmonic hdeg hcoeff).continuousOn
  refine ⟨max C₁ C₂, fun y hy ξ w ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  obtain ⟨h₁, h₂⟩ := norm_sub_orthogonalKerProjection_le_and_norm_le hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) ξ w
  exact ⟨h₁.trans (by gcongr; exact (hC₁ y hy).trans (le_max_left _ _)),
    h₂.trans (by gcongr; exact (hC₂ y hy).trans (le_max_right _ _))⟩

/-- *The fast part of the inverse of the frozen normal model is bounded uniformly over a window of
divisors and over all nonzero frequencies.* For a family of monic polynomials $`P(y)` of a fixed
degree $`m \ge 1` whose coefficients depend continuously on $`y`, and a compact set {lean}`K` of
parameters, there is one constant $`C` such that, at the vortex of $`P(y)` for every $`y \in K`,
every frequency $`\xi \ne 0` and every $`f`, the pair $`(u, v) = T_{\xi}^{-1} f` satisfies
$`\|u - \pi u\|_{H^1} \le C \|f\|` and $`\|v\|_{H^1} \le C \|f\|`. The slow part $`\pi u` has values
$`b_P(\xi^{-1}) (\Pi f_2)`
({name}`TauCeti.SeibergWitten.starProjection_fst_sobolevFrequencyNormalModelEquiv_symm`). -/
theorem
    exists_forall_norm_inverse_sobolevFrequencyNormalModel_fst_sub_le_and_norm_snd_le_of_isCompact :
    ∃ C, ∀ y ∈ K, ∀ ξ : ℂ, ξ ≠ 0 → ∀ f : WithLp 2 (L² × L²),
      ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1 -
          ContinuousLinearMap.orthogonalKerProjection Vortex.sobolevFieldValues
            (Vortex.sobolevGaugeFixedOperator (Vortex.polynomialVortexLp (P y)))
            ((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).1‖ ≤
          C * ‖f‖ ∧
        ‖((sobolevFrequencyNormalModel (Vortex.polynomialVortexLp (P y)) ξ).inverse f).2‖ ≤
          C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_sub_orthogonalKerProjection_le_and_norm_le_of_isCompact
    hm hmonic hdeg hcoeff hK
  refine ⟨C, fun y hy ξ hξ f ↦ ?_⟩
  obtain ⟨hx, hsol, hlim, hcov⟩ := Vortex.polynomialVortex_spec (hmonic y) ((hdeg y).symm ▸ hm)
  have h := hC y hy ξ ((sobolevFrequencyNormalModelEquiv ξ hx hsol hlim hcov
    (Vortex.polynomialVortexLp_ae_eq _) hξ).symm f)
  rw [sobolevFrequencyNormalModel_sobolevFrequencyNormalModelEquiv_symm_apply] at h
  rw [inverse_sobolevFrequencyNormalModel ξ hx hsol hlim hcov (Vortex.polynomialVortexLp_ae_eq _)
    hξ]
  exact h

end Window

end TauCeti.SeibergWitten
