/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Continuation
public import TauCeti.Geometry.Symplectic.Floer.Plane.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The perturbation of a PSS plane with a continuation neck

The index of the linearized operator along a PSS plane is compared for different end Hamiltonians by
gluing a continuation cylinder into the end of the plane. This file constructs the perturbation
datum of that gluing. It is the plane counterpart of the datum
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Continuation")}`TauCeti.Floer.pairOfPantsContinuationPerturbation`
on the pair of pants.

For period-one Hamiltonians $`G` (inner) and $`H` (outer) and a neck position $`L`, the perturbation
{forward}`TauCeti.Floer.PSSPlane.continuationPerturbation` of a PSS plane is
$`\beta(\varepsilon s - 1) C(\varepsilon s - L, t) dt` in the end coordinates $`(s, t)` of the
plane, where $`\varepsilon` is the sign of its end, $`\beta` is the smooth transition from $`0` to
$`1` and {forward_lean}`C = TauCeti.Floer.continuationHomotopy G H` is the continuation homotopy
from $`G` to $`H`. At each point it is the perturbation of the plane
({name}`TauCeti.Floer.PSSPlane.perturbation`) given by the Hamiltonian
$`t \mapsto C(\varepsilon s - L, t)` frozen at the height of that point
({forward}`TauCeti.Floer.PSSPlane.continuationPerturbation_eq_perturbation`). So it is the
perturbation of $`G` below the neck, where $`\varepsilon s \le L`
({forward}`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`), and the perturbation of $`H`
beyond it, where $`\varepsilon s \ge L + 1`
({forward}`TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`). It is smooth on the
whole plane, across the pole, where it vanishes
({forward}`TauCeti.Floer.PSSPlane.contDiff_uncurry_continuationPerturbation`). As the neck position
tends to infinity, the plane with this datum breaks into the plane of $`G` and the continuation
cylinder from $`G` to $`H`. The additivity of the index under this gluing is proved in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.Index`.

## Main definitions

* {forward}`TauCeti.Floer.PSSPlane.continuationPerturbation`: the perturbation of a PSS plane with a
  continuation neck from $`G` to $`H` at the height $`L`.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.continuationPerturbation_of_le`,
  {forward}`TauCeti.Floer.PSSPlane.continuationPerturbation_of_add_one_le`: it is the perturbation
  of $`G` below the neck and of $`H` beyond it.
* {forward}`TauCeti.Floer.PSSPlane.contDiff_uncurry_continuationPerturbation`: it is smooth.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  PSS planes and the gluing of cylinders to their ends.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on gluing continuation cylinders to the ends of punctured spheres.
-/

public section

noncomputable section

open Function Filter Topology Real

namespace TauCeti.Floer.PSSPlane

/-! ### The perturbation with a continuation neck -/

section Perturbation

variable {M : Type*}

/-- The *perturbation of a PSS plane with a continuation neck* from the inner Hamiltonian {lean}`G`
to the outer Hamiltonian {lean}`H` at the height {lean}`L`. At $`w \in \mathbb{C}` and $`x \in M` it
is the covector $`\beta(\varepsilon s - 1) C(\varepsilon s - L, t, x) dt`, where $`(s, t)` are the
end coordinates of {lean}`w`, $`\varepsilon` is the sign of the end, $`\beta` is the smooth
transition and {forward_lean}`C = TauCeti.Floer.continuationHomotopy G H` is the continuation
homotopy from {lean}`G` to {lean}`H`. -/
def continuationPerturbation (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ) (w : ℂ) (x : M) :
    ℂ →L[ℝ] ℝ :=
  (smoothTransition (p.endSign * (p.endCoord w).re - 1) *
      continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, (p.endCoord w).im) x) •
    p.endAngularForm w

theorem continuationPerturbation_def (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ) (w : ℂ) (x : M) :
    p.continuationPerturbation G H L w x =
      (smoothTransition (p.endSign * (p.endCoord w).re - 1) *
          continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, (p.endCoord w).im) x) •
        p.endAngularForm w :=
  (rfl)

/-- *The datum at a point is that of a frozen Hamiltonian.* At {lean}`w`, the perturbation with a
continuation neck is the perturbation of the plane given by the Hamiltonian
$`t \mapsto C(\varepsilon s - L, t)`, the continuation homotopy frozen at the height
$`\varepsilon s` of {lean}`w`. -/
theorem continuationPerturbation_eq_perturbation (p : PSSPlane) (G H : ℝ → M → ℝ) (L : ℝ)
    (w : ℂ) :
    p.continuationPerturbation G H L w =
      p.perturbation (fun t x ↦ continuationHomotopy G H (p.endSign * (p.endCoord w).re - L, t) x)
        w := by
  funext x
  rw [continuationPerturbation_def, perturbation_def]

variable {p : PSSPlane} {G H : ℝ → M → ℝ} {L : ℝ}

/-- *Below the neck the datum is the perturbation of {lean}`G`.* At a point whose signed
longitudinal coordinate is at most the neck position {lean}`L`, the perturbation with a continuation
neck is the perturbation of the plane given by {lean}`G`. -/
theorem continuationPerturbation_of_le {w : ℂ} (hw : p.endSign * (p.endCoord w).re ≤ L) (x : M) :
    p.continuationPerturbation G H L w x = p.perturbation G w x := by
  rw [continuationPerturbation_def, perturbation_def,
    continuationHomotopy_of_nonpos (by dsimp only; linarith)]

/-- *Beyond the neck the datum is the perturbation of {lean}`H`.* At a point whose signed
longitudinal coordinate is at least $`L + 1`, the perturbation with a continuation neck is the
perturbation of the plane given by {lean}`H`. -/
theorem continuationPerturbation_of_add_one_le {w : ℂ}
    (hw : L + 1 ≤ p.endSign * (p.endCoord w).re) (x : M) :
    p.continuationPerturbation G H L w x = p.perturbation H w x := by
  rw [continuationPerturbation_def, perturbation_def,
    continuationHomotopy_of_one_le (by dsimp only; linarith)]

/-- Without a change of Hamiltonian the datum is the perturbation of the plane. -/
@[simp]
theorem continuationPerturbation_self (H : ℝ → M → ℝ) (L : ℝ) :
    p.continuationPerturbation H H L = p.perturbation H := by
  funext w x
  rw [continuationPerturbation_def, perturbation_def, continuationHomotopy_self]

/-- *The datum with a continuation neck is smooth.* For period-one Hamiltonians {lean}`G`, {lean}`H`
which are $`C^n` on $`\mathbb{R} \times V`, the component of the perturbation with a continuation
neck along a tangent vector {lean}`v`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}` of the plane, is $`C^n` jointly in the domain
point and the target point, including across the pole, near which it vanishes. -/
theorem contDiff_uncurry_continuationPerturbation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {n : ℕ∞} {G H : ℝ → V → ℝ} (hG : Periodic G 1) (hH : Periodic H 1)
    (hGs : ContDiff ℝ n (uncurry G)) (hHs : ContDiff ℝ n (uncurry H)) (L : ℝ) (v : ℂ) :
    ContDiff ℝ n (uncurry fun z x ↦
      p.continuationPerturbation G H L (Complex.equivRealProdCLM.symm z) x v) := by
  -- The height is carried along as a coordinate of the target point: at `w`, the datum is the
  -- perturbation of the plane given by `K t (σ, x) = C(σ - L, t, x)`, read at `(ε s(w), x)`.
  set K : ℝ → ℝ × V → ℝ := fun t y ↦ continuationHomotopy G H (y.1 - L, t) y.2
  have hK : Periodic K 1 := fun t ↦ funext fun y ↦
    congrFun (continuationHomotopy_add_one hG hH (y.1 - L) t) y.2
  have hKs : ContDiff ℝ n (uncurry K) :=
    (contDiff_uncurry_continuationHomotopy hGs hHs).comp
      (((contDiff_snd.fst.sub contDiff_const).prodMk contDiff_fst).prodMk contDiff_snd.snd)
  have hP := p.contDiff_uncurry_perturbation hK hKs v
  have heq (z : ℝ × ℝ) (x : V) : p.continuationPerturbation G H L
      (Complex.equivRealProdCLM.symm z) x v = p.perturbation K (Complex.equivRealProdCLM.symm z)
        (p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm z)).re, x) v := by
    rw [continuationPerturbation_def, perturbation_def]
  refine contDiff_iff_contDiffAt.2 fun ⟨z, x⟩ ↦ ?_
  by_cases hz : ‖Complex.equivRealProdCLM.symm z‖ < Real.exp (2 * π)
  · -- Near the pole the datum vanishes identically.
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × V ↦ ‖Complex.equivRealProdCLM.symm q.1‖) (z, x) :=
      by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const hz] with ⟨z', x'⟩ hq
    rw [uncurry_apply_pair, continuationPerturbation_eq_perturbation,
      perturbation_eq_zero_of_norm_le hq.le, zero_apply]
  · have hw₀ : Complex.equivRealProdCLM.symm z ≠ 0 := by
      intro h
      rw [h, norm_zero] at hz
      exact hz (Real.exp_pos _)
    have hre : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦
        (p.endCoord (Complex.equivRealProdCLM.symm q.1)).re) (z, x) :=
      (p.contDiffAt_re_endCoord hw₀).comp (z, x) (f := fun q : (ℝ × ℝ) × V ↦
        Complex.equivRealProdCLM.symm q.1)
        (Complex.equivRealProdCLM.symm.contDiff.comp contDiff_fst).contDiffAt
    have hσ : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × V ↦
        (q.1, (p.endSign * (p.endCoord (Complex.equivRealProdCLM.symm q.1)).re, q.2))) (z, x) :=
      contDiffAt_fst.prodMk ((contDiffAt_const.mul hre).prodMk contDiffAt_snd)
    exact (hP.contDiffAt.comp _ hσ).congr_of_eventuallyEq
      (.of_forall fun ⟨z', x'⟩ ↦ by simp only [comp_apply, uncurry_apply_pair, heq])

end Perturbation

end TauCeti.Floer.PSSPlane
