/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Symplectic
public import TauCeti.Geometry.Manifold.Morse.ComplexProjectiveSpace
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.ComplexProjectiveSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points of small autonomous Hamiltonians on $`\mathbb{CP}^n`

Let $`\mathbb{CP}^n` carry its Fubini–Study form $`\omega_{FS}`
({name}`TauCeti.ComplexProjectiveSpace.fubiniStudyForm`), and let
{forward_lean}`f = TauCeti.ComplexProjectiveSpace.momentFunction w` be its moment function
$`[z] \mapsto \sum_j w_j \|z_j\|^2` on unit vectors $`z`, for pairwise distinct weights $`w`. It is
a perfect Morse function with the $`n + 1` critical points $`[e_k]`, the classes of the unit
coordinate vectors, and the Betti numbers of $`\mathbb{CP}^n` with coefficients in any division ring
add up to $`n + 1` ({name}`TauCeti.ComplexProjectiveSpace.sum_bettiNumber`). It is the component
along $`i \operatorname{diag}(w)` of the moment map
{name}`TauCeti.ComplexProjectiveSpace.unitaryMomentMap` of $`U(n + 1)` acting on $`\mathbb{CP}^n`
({forward}`TauCeti.ComplexProjectiveSpace.momentFunction_eq_unitaryMomentMap`), which is a moment
map for the rescaled form $`-2\pi \omega_{FS}`, not for $`\omega_{FS}` itself.

For $`\varepsilon > 0` small, the time-one map $`\varphi_{\varepsilon}` of the autonomous
Hamiltonian $`\varepsilon f` fixes exactly the points $`[e_k]`
({forward}`TauCeti.ComplexProjectiveSpace.exists_pos_forall_fixedPoints_eq_range_mk_single`), and
each of them is a nondegenerate fixed point
({forward (full := TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt)}`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt`,
in the namespace {name}`TauCeti.ComplexProjectiveSpace`). This is the statement for every Morse
function on a closed symplectic manifold, in the namespace
{name}`TauCeti.SmoothTwoForm.IsNondegenerate`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul)}`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul`),
applied to $`f`: the fixed points of $`\varphi_{\varepsilon}` are the critical points of $`f`, the
starting points of the constant $`1`-periodic orbits, which are contractible. So
$`\varphi_{\varepsilon}` has exactly as many fixed points as the total Betti number of
$`\mathbb{CP}^n`, all of them nondegenerate
({forward}`TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber`):
the lower bound by the total Betti number in the Arnold conjecture for nondegenerate Hamiltonian
diffeomorphisms is attained on $`\mathbb{CP}^n`, for every field of coefficients.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.momentFunction_eq_unitaryMomentMap`: the moment function
  is a component of the unitary moment map.
* {forward}`TauCeti.ComplexProjectiveSpace.exists_pos_forall_fixedPoints_eq_range_mk_single`: for
  small $`\varepsilon > 0`, the time-one map of $`\varepsilon f` fixes exactly the points $`[e_k]`.
* {forward (full := TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt)}`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: for small $`\varepsilon > 0`, the
  time-one map of $`\varepsilon f` has exactly $`n + 1` fixed points, all nondegenerate.
* {forward}`TauCeti.ComplexProjectiveSpace.exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber`:
  their number is the total Betti number of $`\mathbb{CP}^n` with coefficients in any division ring.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the Hamiltonian $`\varepsilon H` of a Morse function $`H`).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 11 (the Arnold conjecture).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} {w : Fin (n + 1) → ℝ}

/-- *The moment function is a component of the unitary moment map.* The moment function with weights
{lean}`w` on $`\mathbb{CP}^n` is the component of the moment map
{name}`TauCeti.ComplexProjectiveSpace.unitaryMomentMap` of $`U(n + 1)` along the element
$`i \operatorname{diag}(w)` of the Lie algebra of the diagonal torus. That map is a moment map for
the rescaled form $`-2\pi \omega_{FS}`, not for the Fubini–Study form $`\omega_{FS}` used in the
fixed-point theorems below. -/
theorem momentFunction_eq_unitaryMomentMap (w : Fin (n + 1) → ℝ) (x : ComplexProjectiveSpace n) :
    momentFunction w x = unitaryMomentMap n x (unitaryTorusLieMap (Fin (n + 1)) w) := by
  obtain ⟨y, rfl⟩ := mk_surjective n x
  rw [apply_unitaryTorusLieMap, unitaryTorusRestriction_unitaryMomentMap_mk, momentFunction_mk]

/-- *Small multiples of the moment function on $`\mathbb{CP}^n` fix the coordinate points.* For
pairwise distinct weights {lean}`w` there is $`\varepsilon_0 > 0` such that for
$`0 < \varepsilon \le \varepsilon_0` the time-one map of the autonomous Hamiltonian
$`\varepsilon \cdot \operatorname{momentFunction}(w)` on $`\mathbb{CP}^n` with its Fubini–Study form
fixes exactly the $`n + 1` classes $`[e_k]` of the unit coordinate vectors. -/
theorem exists_pos_forall_fixedPoints_eq_range_mk_single (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) =
        range fun k : Fin (n + 1) ↦ mk n ⟨EuclideanSpace.single k 1, by simp⟩ := by
  have h := (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate
  simpa only [criticalPoints_momentFunction hw] using
    h.exists_pos_forall_fixedPoints_timeDependentFlowOf_smul_eq_criticalPoints
      (contMDiff_momentFunction w)

/-- *Small multiples of the moment function on $`\mathbb{CP}^n`.* For pairwise distinct weights
{lean}`w` there is $`\varepsilon_0 > 0` such that for $`0 < \varepsilon \le \varepsilon_0` the
time-one map of the autonomous Hamiltonian $`\varepsilon \cdot \operatorname{momentFunction}(w)` on
$`\mathbb{CP}^n` with its Fubini–Study form has exactly $`n + 1` fixed points, and each of them is a
nondegenerate fixed point. -/
theorem exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt (hw : Injective w) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1)).encard =
          n + 1 ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1),
          IsNondegenerateFixedPt 𝓘(ℝ, Fin n → ℂ) (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) x := by
  have h := (isSymplectic_fubiniStudyForm (n := n)).isNondegenerate
  simpa only [totalCriticalCount_momentFunction hw] using
    h.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul
      (isMorse_momentFunction hw)

/-- *The nondegenerate Arnold bound is sharp on $`\mathbb{CP}^n`.* For pairwise distinct weights
{lean}`w` and every division ring {lean}`k` there is $`\varepsilon_0 > 0` such that for
$`0 < \varepsilon \le \varepsilon_0` the time-one map of the autonomous Hamiltonian
$`\varepsilon \cdot \operatorname{momentFunction}(w)` on $`\mathbb{CP}^n` with its Fubini–Study form
has all its fixed points nondegenerate, and exactly as many of them as the total Betti number
$`\sum_{j \le 2n} \dim H_j(\mathbb{CP}^n; k)`. -/
theorem exists_pos_forall_encard_fixedPoints_eq_sum_bettiNumber (hw : Injective w) (k : Type)
    [DivisionRing k] :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1)).encard =
          ((∑ j ∈ Finset.range (2 * n + 1), bettiNumber k (ComplexProjectiveSpace n) j : ℕ) : ℕ∞) ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1),
          IsNondegenerateFixedPt 𝓘(ℝ, Fin n → ℂ) (timeDependentFlowOf
            (fun _ ↦ (fubiniStudyForm n).hamiltonianVectorField (ε • momentFunction w)) 0 1) x := by
  rw [sum_bettiNumber n k]
  exact_mod_cast exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt hw

end TauCeti.ComplexProjectiveSpace
