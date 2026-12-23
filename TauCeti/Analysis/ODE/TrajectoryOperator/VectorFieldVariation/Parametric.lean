/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.ParametricSection
public import TauCeti.Analysis.ODE.TrajectoryOperator.VectorFieldVariation
import scripts.DocRoles

set_option doc.verso true

/-!
# Local parametric transversality of trajectories of a fixed-base lift

Let $`\pi : E \to F` be a surjective linear map of finite-dimensional real inner product spaces, and
let the vector field $`W` on $`E` lift the vector field $`b` on $`F`, that is
$`\pi \circ W = b \circ \pi`. Perturbing $`W` by finitely many *vertical* fields $`Y_i`, with values
in $`\ker \pi`, gives the family $`W_l = W + \sum_i l_i Y_i`, $`l \in \mathbb{R}^N`, of fields which
all lift the same base field $`b`, since $`\pi` kills every $`Y_i`. So the base dynamics is never
perturbed, and only the fibre directions of the trajectories move.

This file proves that such vertical perturbations suffice for transversality near a trajectory
$`\gamma` of $`W` whose base trajectory is already regular. Suppose that the linearized operator
$`D_{\gamma} \xi = \xi' - DW(\gamma) \xi` from $`W^{1,2}(\mathbb{R}, E)` to $`L^2(\mathbb{R}, E)` is
Fredholm, that the linearized operator $`\eta \mapsto \eta' - Db(\pi \gamma) \eta` of the base
trajectory $`\pi \circ \gamma` is onto, and that $`\gamma` passes through a point $`\gamma s_0` only
once. Then for every neighbourhood $`U` of $`\gamma s_0`:

* finitely many smooth compactly supported vertical fields $`Y_i` supported in $`U` already make the
  universal linearization $`(\xi, \mu) \mapsto D_{\gamma} \xi - \sum_i \mu_i Y_i(\gamma)` onto
  ({name}`TauCeti.exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp`), since the
  cokernel of $`D_{\gamma}` is finite-dimensional and the vertical variations localized in $`U` fill
  it
  ({name}`TauCeti.range_trajectoryOperator_sup_span_vectorFieldVariations_eq_top_of_comp_eq_comp`);
* if $`W` is $`C^n` with $`n` above Smale's threshold $`\max(\operatorname{index}(D_{\gamma}), 0)`,
  then near $`(0, 0)` in $`W^{1,2}(\mathbb{R}, E) \times \mathbb{R}^N` the parameters $`l` carrying
  a trajectory $`\gamma + \xi` of $`W_l` whose linearized operator is not onto form a nowhere dense
  set
  ({forward}`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp`).

The second statement is the local Sard–Smale theorem for the parametric trajectory section
({name}`TauCeti.WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator`)
applied to these vertical variations. It is the local step of the transversality theorem for lifts
over a fixed regular base, where only the fibre directions may be perturbed: the variations kill the
fibre component of the cokernel of $`D_{\gamma}`, and the surjectivity of the base operator kills
its base component. Passing from a neighbourhood of one trajectory to all trajectories, and to
residual sets of perturbations, needs the compactness of broken trajectories and a countable cover,
and is not asserted here.

## Main results

* {forward}`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp`:
  local parametric transversality of the trajectories of a lift under vertical variations.

## References

* M. Schwarz, _Morse Homology_, Progress in Mathematics *111*, Birkhäuser, 1993, Chapter 2
  (transversality of the universal section through the cokernel of the linearized operator).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Section 3.2 and Appendix A.3 (the universal moduli space
  and parametric transversality).
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {γ : ℝ → E}

namespace TauCeti

/-! ### Local parametric transversality -/

/-- *Local parametric transversality of the trajectories of a fixed-base lift.* Let $`\pi : E \to F`
be a surjective linear map of finite-dimensional real inner product spaces, and let the $`C^n`
vector field {lean}`W` on {lean}`E` lift the $`C^1` vector field {lean}`b` on {lean}`F`, that is
$`\pi \circ W = b \circ \pi`. Let {lean}`γ` be an integral curve of {lean}`W` with bounded range
passing through {lean}`γ s₀` only once, and {lean}`U` a neighbourhood of {lean}`γ s₀`. Suppose that
the linearized operator $`D_{\gamma} \xi = \xi' - DW(\gamma) \xi` from $`W^{1,2}(\mathbb{R}, E)` to
$`L^2(\mathbb{R}, E)` is Fredholm, with {lean}`n` above Smale's threshold
$`\max(\operatorname{index}(D_{\gamma}), 0)`, and that the linearized operator
$`\eta \mapsto \eta' - Db(\pi \gamma) \eta` of the base trajectory is onto.

Then there are finitely many smooth compactly supported vector fields $`Y_i` supported in {lean}`U`
with values in $`\ker \pi`, so that every perturbation $`W + \sum_i l_i Y_i` still lifts {lean}`b`,
a neighbourhood $`Q` of $`(0, 0)` in $`W^{1,2}(\mathbb{R}, E) \times \mathbb{R}^N` and a nowhere
dense set $`B` of parameters with the following property: for $`(\xi, l) \in Q` with $`l \notin B`,
if $`\gamma + \xi` is an integral curve of $`W + \sum_i l_i Y_i`, then its linearized operator
$`\xi \mapsto \xi' - D(W + \sum_i l_i Y_i)(\gamma + \xi) \xi` is onto. -/
theorem exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator_of_comp_eq_comp
    {π : E →L[ℝ] F} (hπ : Surjective π) {W : E → E} {b : F → F} {n : ℕ∞} (hW : ContDiff ℝ n W)
    (hb : ContDiff ℝ 1 b) (hlift : π ∘ W = b ∘ π) (hγW : IsIntegralCurve γ fun _ ↦ W)
    (hbdd : Bornology.IsBounded (range γ))
    {AL : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ W (γ s))
    (hFred : (WeakDerivStep.trajectoryOperator (p := 2) AL).IsFredholm)
    (hindex : (WeakDerivStep.trajectoryOperator (p := 2) AL).index.toNat + 1 ≤ n)
    {BL : Lp (F →L[ℝ] F) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}
    (hBL : BL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] fun s ↦ -fderiv ℝ b (π (γ s)))
    (hsurj : Surjective (WeakDerivStep.trajectoryOperator (p := 2) BL))
    {s₀ : ℝ} (hvisit : comap γ (𝓝 (γ s₀)) ≤ 𝓝 s₀) {U : Set E} (hU : U ∈ 𝓝 (γ s₀)) :
    ∃ (N : ℕ) (Y : Fin N → E → E),
      (∀ i, ContDiff ℝ ∞ (Y i) ∧ HasCompactSupport (Y i) ∧ tsupport (Y i) ⊆ U ∧
        ∀ x, Y i x ∈ π.ker) ∧
      ∃ Q ∈ 𝓝 ((0 : WeakDerivStep volume ⊤ 2
          (ContinuousLinearMap.id ℝ (Lp E 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))))),
          (0 : Fin N → ℝ)),
        ∃ B : Set (Fin N → ℝ), IsNowhereDense B ∧ ∀ ξ l, (ξ, l) ∈ Q → l ∉ B →
          IsIntegralCurve (γ + ⇑(WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ))
            (fun _ x ↦ W x + ∑ i, l i • Y i x) →
          ∀ A : Lp (E →L[ℝ] E) ∞ (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)),
            A =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)] (fun t ↦
              -(fderiv ℝ W (γ t + WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t) +
                ∑ i, l i • fderiv ℝ (Y i)
                  (γ t + WeakDerivStep.toZeroAtInfty (F := E) ENNReal.ofNat_ne_top ξ t))) →
            Surjective (WeakDerivStep.trajectoryOperator (p := 2) A) := by
  have hW₁ : ContDiff ℝ 1 W := hW.of_le (by exact_mod_cast le_add_self.trans hindex)
  -- Finitely many vertical fields span the cokernel of `D_γ`.
  obtain ⟨N, Y, g, hY, hspan⟩ := exists_range_trajectoryOperator_sup_span_eq_top_of_comp_eq_comp
    hπ hW₁ hb hlift hAL hFred.isClosed_range hFred.finite_coker hBL hsurj hγW.continuous hvisit hU
  choose hYs hYc hYU hYker hYg using hY
  have hYγ (i : Fin N) : MemLp (fun s ↦ Y i (γ s)) 2 (volume.restrict ((⊤ : Opens ℝ) : Set ℝ)) :=
    (Lp.memLp (g i)).ae_eq (hYg i)
  have hg : (fun i ↦ (hYγ i).toLp _) = g :=
    funext fun i ↦ Lp.ext (((hYγ i).coeFn_toLp).trans (hYg i).symm)
  obtain ⟨Q, hQ, B, hB, hQB⟩ :=
    WeakDerivStep.exists_mem_nhds_isNowhereDense_forall_surjective_trajectoryOperator (p := 2)
      hγW.continuous hbdd ENNReal.ofNat_ne_top hγW hYγ hW
      (fun i ↦ (hYs i).of_le (WithTop.coe_le_coe.2 le_top)) hAL hFred (by rwa [hg]) hindex
  exact ⟨N, Y, fun i ↦ ⟨hYs i, hYc i, hYU i, hYker i⟩, Q, hQ, B, hB, hQB⟩

end TauCeti
