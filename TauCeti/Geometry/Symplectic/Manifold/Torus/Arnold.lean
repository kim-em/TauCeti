/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Torus.Degenerate
public import TauCeti.Geometry.Symplectic.Hamiltonian.Arnold
public import TauCeti.Geometry.Symplectic.Hamiltonian.ConstantOrbit.Manifold
public import TauCeti.Geometry.Symplectic.Manifold.Torus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points of small autonomous Hamiltonians on the symplectic torus

Let $`T = \prod_{i \in \iota \oplus \iota} \operatorname{AddCircle}(p(i))` be the torus of dimension
$`2 |\iota|` with its standard symplectic form $`\omega_T` ({name}`TauCeti.torusSymplecticForm`),
and let $`f` = {forward_lean (ns := TauCeti)}`TauCeti.torusCos p` be its cosine Morse function
$`x \mapsto \sum_i \cos(2\pi x_i / p_i)`. For the two-torus this is the classical function with one
minimum, two saddles and one maximum, the critical structure of the height function of the standard
embedded torus. The function $`f` has $`2^{2 |\iota|}` critical points
({name}`TauCeti.totalCriticalCount_torusCos`), the total Betti number of $`T`, since $`f` is a
perfect Morse function
({name (scope := "TauCeti.Geometry.Manifold.Morse.Perfect")}`TauCeti.isPerfectMorse_torusCos`).

For $`\varepsilon > 0` small, the time-one map $`\varphi_{\varepsilon}` of the autonomous
Hamiltonian $`\varepsilon f` has exactly these $`2^{2 |\iota|}` fixed points, and each of them is
nondegenerate
({forward}`TauCeti.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos`).
This is the case of $`f` of the statement for every Morse function on a closed manifold, in the
namespace {name}`TauCeti.SmoothTwoForm.IsNondegenerate`
({name (full := TauCeti.SmoothTwoForm.IsNondegenerate.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul)}`exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul`):
the fixed points of $`\varphi_{\varepsilon}` are the critical points of $`f`, and those are
nondegenerate fixed points because $`f` is Morse. So the lower bound by the total Betti number in
the Arnold conjecture for nondegenerate Hamiltonian diffeomorphisms is attained on every
even-dimensional torus.

On the two-torus the degenerate lower bound is smaller. Every smooth function on $`T^2` has at least
$`c(T^2) = 3` critical points ({name}`TauCeti.minCriticalCount_torus_of_card_eq_two`), and the
critical points of $`f` are fixed by the time-one map of $`\varepsilon f` for every $`\varepsilon`
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.criticalPoints_subset_fixedPoints_timeDependentFlowOf`).
So $`\varphi_{\varepsilon}` has at least four fixed points, strictly more than the bound
$`c(T^2) = 3` of the degenerate Arnold comparison
({name}`TauCeti.SmoothTwoForm.DegenerateArnoldCriticalNumberStatement`)
({forward}`TauCeti.minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos`): on
$`T^2` the degenerate bound $`3` and the total Betti number $`4` are different numbers, and
$`\varepsilon f` meets the second.

## Main results

* {forward}`TauCeti.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos`:
  for small $`\varepsilon > 0`, the time-one map of $`\varepsilon f` has exactly $`2^{2 |\iota|}`
  fixed points, all nondegenerate.
* {forward}`TauCeti.minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos`: on
  the two-torus ($`\iota` a single index), $`c(T^2) = 3` is strictly smaller than the number of
  fixed points of the time-one map of every multiple $`\varepsilon f`.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Appendix 9.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the Hamiltonian $`\varepsilon H` of a Morse function $`H`).
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Chapter 11 (the Arnold conjecture and its degenerate form).
-/

public section

open Function Set
open scoped Manifold ContDiff

namespace TauCeti

variable {ι : Type*} [Fintype ι] (p : ι ⊕ ι → ℝ) [∀ i, Fact (0 < p i)]

/-- *Small multiples of the cosine function on a symplectic torus.* On the torus
$`T = \prod_{i \in \iota \oplus \iota} \operatorname{AddCircle}(p(i))` with its standard symplectic
form, there is $`\varepsilon_0 > 0` such that for $`0 < \varepsilon \le \varepsilon_0` the time-one
map of the autonomous Hamiltonian $`\varepsilon \cdot \operatorname{torusCos}(p)` has exactly
$`2^{2 |\iota|}` fixed points, the total Betti number of $`T`, and each of them is a nondegenerate
fixed point. -/
theorem exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_torusCos :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      (fixedPoints (timeDependentFlowOf
          (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1)).encard =
          2 ^ Fintype.card (ι ⊕ ι) ∧
        ∀ x ∈ fixedPoints (timeDependentFlowOf
            (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1),
          IsNondegenerateFixedPt (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))
            (timeDependentFlowOf
              (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1) x := by
  have h := (isSymplectic_torusSymplecticForm p).isNondegenerate
  simpa only [totalCriticalCount_torusCos] using
    h.exists_pos_forall_encard_fixedPoints_eq_and_isNondegenerateFixedPt_timeDependentFlowOf_smul
      (isMorse_torusCos p)

/-- *The degenerate Arnold bound on the two-torus is not attained by the cosine function.* On the
standard symplectic two-torus $`T^2` = {lean}`∀ i : ι ⊕ ι, AddCircle (p i)`, with {lean}`ι` a single
index, for instance {name}`Unit`, the time-one map of the autonomous Hamiltonian
{lean}`ε • torusCos p` fixes the four critical points of {lean}`torusCos p` for every {lean}`ε`, so
it has more fixed points than the minimal number $`c(T^2) = 3` of critical points of a smooth
function on $`T^2`. -/
theorem minCriticalCount_lt_encard_fixedPoints_timeDependentFlowOf_smul_torusCos
    (hι : Fintype.card ι = 1) (ε : ℝ) :
    minCriticalCount (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (∀ i, AddCircle (p i)) <
      (fixedPoints (timeDependentFlowOf
        (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1)).encard := by
  have h := (isSymplectic_torusSymplecticForm p).isNondegenerate
  -- Every critical point of `torusCos p` is a critical point of `ε • torusCos p`, hence fixed.
  have hsub : criticalPoints (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (torusCos p) ⊆
      fixedPoints (timeDependentFlowOf
        (fun _ ↦ (torusSymplecticForm p).hamiltonianVectorField (ε • torusCos p)) 0 1) := by
    have hεf : ContMDiff (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 (ε • torusCos p) :=
      ((contDiff_const_smul ε).comp_contMDiff (contMDiff_torusCos p)).of_le (by simp)
    refine Subset.trans (fun x hx ↦ ?_)
      (h.criticalPoints_subset_fixedPoints_timeDependentFlowOf hεf 0 1)
    rw [mem_criticalPoints] at hx ⊢
    rw [mvfderiv_const_smul_field, hx, smul_zero]
  have hcard : Fintype.card (ι ⊕ ι) = 2 := by simp [hι]
  rw [minCriticalCount_torus_of_card_eq_two hcard p]
  calc (3 : ℕ∞) < 4 := by norm_num
    _ = (criticalPoints (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)) (torusCos p)).encard := by
      rw [← totalCriticalCount_def, totalCriticalCount_torusCos, hcard]
      norm_num
    _ ≤ _ := encard_le_encard hsub

end TauCeti
