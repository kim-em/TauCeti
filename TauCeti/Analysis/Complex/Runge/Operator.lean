/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Topology.FilledIn
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Runge.Rational.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The finite-rank Runge approximation operator

Via rational Runge approximation ({name}`IsCompact.exists_rational_norm_sub_sum_smul_le` in
{module}`TauCeti.Analysis.Complex.Runge.Rational.Basic`), this file establishes the vector-valued
finite-rank Runge operator
({forward}`TauCeti.IsFilledIn.exists_differentiableOn_norm_sub_sum_smul_le`) without requiring
$`\Omega` to be open, together with a fixed compact collar $`L`
($`K \subseteq \operatorname{interior}(L)` and $`L \subseteq V`) chosen independently of
$`\varepsilon`. Applying the finite-rank operator to families depending on parameters is studied in
{module -checked}`TauCeti.Analysis.Complex.Runge.Parameter`.

## Main results

* {forward}`TauCeti.IsFilledIn.exists_differentiableOn_norm_sub_sum_smul_le`: vector-valued
  finite-rank Runge operator with compact-collar control for compact sets filled in an arbitrary
  $`\Omega \subseteq \mathbb{C}`.

## References

* A. Rainer, _Advanced Complex Analysis_, Theorems 10.3 and 11.1.
* L. Hörmander, _An Introduction to Complex Analysis in Several Variables_, 3rd ed.,
  Theorem 1.3.9.
-/

public section

open Set

universe u

namespace TauCeti

/-- *Finite-rank Runge approximation operator.* Let {lean}`K` be a compact set filled in
$`\Omega \subseteq \mathbb{C}` (without requiring {lean}`Ω` to be open), and let {lean}`V` be an
open neighbourhood of {lean}`K`. Then there is a compact set $`L` with
$`K \subseteq \operatorname{interior}(L)` and $`L \subseteq V` such that for every
$`\varepsilon > 0` there are finitely many evaluation points
$`\zeta(i) \in \operatorname{interior}(L) \setminus K` and functions
$`g i : \mathbb{C} \to \mathbb{C}` holomorphic on {lean}`Ω` such that every $`f : \mathbb{C} \to F`
into a complex normed space, holomorphic on {lean}`V` and bounded by $`M` on $`L`, satisfies
$`\|f(w) - \sum_i g(i)(w) \bullet f(\zeta(i))\| \le \varepsilon \cdot M` for all $`w \in K`.

The collar $`L` depends only on {lean}`K` and {lean}`V`, and the points $`\zeta i` and holomorphic
kernels $`g(i)` depend only on {lean}`K`, {lean}`Ω`, $`L`, and $`\varepsilon`, not on $`f`, $`M`, or
$`F`. The resulting operator $`f \mapsto \sum_i g(i)(\cdot) \bullet f(\zeta(i))` is linear in $`f`,
takes values in functions holomorphic on {lean}`Ω`, and has finite rank for scalar $`f`. -/
theorem IsFilledIn.exists_differentiableOn_norm_sub_sum_smul_le {K Ω V : Set ℂ}
    (hfill : IsFilledIn K Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ L : Set ℂ, IsCompact L ∧ K ⊆ interior L ∧ L ⊆ V ∧
      ∀ {ε : ℝ}, 0 < ε →
        ∃ (N : ℕ) (ζ : Fin N → ℂ) (g : Fin N → ℂ → ℂ),
          (∀ i, ζ i ∈ interior L \ K) ∧ (∀ i, DifferentiableOn ℂ (g i) Ω) ∧
          ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : ℂ → F) (M : ℝ),
            DifferentiableOn ℂ f V → (∀ z ∈ L, ‖f z‖ ≤ M) →
            ∀ w ∈ K, ‖f w - ∑ i, g i w • f (ζ i)‖ ≤ ε * M := by
  obtain ⟨L, hL, hKL, hLV, hop⟩ := hK.exists_rational_norm_sub_sum_smul_le.{u} hV hKV
    fun _ hx ↦ hfill.compl_inter_connectedComponentIn_nonempty hKΩ hx
  refine ⟨L, hL, hKL, hLV, fun {ε} hε ↦ ?_⟩
  obtain ⟨N, ζ, p, q, hζ, -, hqΩ, hle⟩ := hop hε
  refine ⟨N, ζ, fun i w ↦ (p i).eval w / (q i).eval w, hζ, fun i ↦
    Polynomial.differentiableOn_eval_div_eval fun z hz h0 ↦ (hqΩ i z h0).1 hz,
    fun f M hf hM w hw ↦ hle f M hf hM w hw⟩

end TauCeti
