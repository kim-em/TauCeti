/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.CurvedBoundary.HigherOrderEstimate
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`H^2` and $`H^{m+2}` estimates up to a curved boundary normalized by the ellipticity constant

On a bounded open set $`\Omega` with $`C^{1,1}`, respectively $`C^{m+2}`, boundary, the weak
solutions $`u \in H^1_0(\Omega)` of the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = F` in $`\Omega`, $`u = 0`
on $`\partial\Omega`,

satisfy the global estimates

$`\|u\|_{W^{2,2}(\Omega)} \le C (\|u\|_{L^2(\Omega)} + \|F\|_{L^2(\Omega)})` and
$`\|u\|_{W^{m+2,2}(\Omega)} \le C (\|u\|_{L^2(\Omega)} + \|F\|_{W^{m,2}(\Omega)})`

with constants that depend on the ellipticity constants $`\lambda`, $`\Lambda` and on bounds for the
coefficients
({name}`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph` in
{module}`TauCeti.Analysis.PDE.Regularity.CurvedBoundary`, and
{name}`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph` in
{module}`TauCeti.Analysis.PDE.Regularity.CurvedBoundary.HigherOrderEstimate`). Replacing
$`(a, b, c, F)` by $`(a / \lambda, b / \lambda, c / \lambda, F / \lambda)` changes neither the weak
solutions nor the regularity of $`u`, and normalizes the ellipticity constants to $`1` and
$`\Lambda / \lambda`. This file states both estimates in this normalized form: the constant depends
on $`\lambda` and $`\Lambda` only through a bound $`\mathrm{ratio}` for $`\Lambda / \lambda`, the
coefficient bounds are measured relative to $`\lambda`, and the forcing enters as
$`\|F\| / \lambda`.

* {forward (full := TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul)}`exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul`
  (in the namespace TauCeti.PDE): the global $`H^2` estimate up to a $`C^{1,1}` boundary, for $`a`
  uniformly elliptic with constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` whose
  bilinear forms are $`K`-Lipschitz with $`K \le M \lambda`, and $`b`, $`c` with
  $`\|b\| \le \beta \lambda`, $`|c| \le \gamma \lambda`.
* {forward}`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul`:
  the global $`H^{m+2}` estimate up to a $`C^{m+2}` boundary, for $`a` uniformly elliptic with
  constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` whose entries have derivatives
  of order at most $`m + 1` bounded by $`A \lambda`, and $`b`, $`c` whose derivatives of order at
  most $`m` are bounded by $`B \lambda`.

The local estimates near a single boundary portion, from which the global ones are assembled, are
normalized in the same way. For a solution $`u \in H^1(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = F` vanishing on the portion, its restriction to a neighbourhood
$`V` of the boundary point satisfies
$`\|u\|_{W^{k,2}(\Omega \cap V)} \le C (\|F\| / \lambda + \|u\|_{H^1(\Omega)})`, with $`V` and $`C`
independent of $`\lambda`:

* {forward (full := TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph_of_le_mul)}`exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph_of_le_mul`
  (in the namespace TauCeti.PDE): $`k = 2`, near a $`C^{1,1}` graph, for $`K`-Lipschitz $`a` with
  $`K \le M \lambda` and $`F \in L^2(\Omega)`.
* {forward}`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph_of_le_mul`:
  $`k = m + 2`, near a $`C^{m+2}` graph, for $`a` whose entries have derivatives of order at most
  $`m + 1` bounded by $`A \lambda`, and $`F \in W^{m,2}(\Omega)`.

The local estimates at a flat boundary have the same normalized form
({name (scope := "TauCeti.Analysis.PDE.Regularity.FlatBoundary.Estimate")}`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_mapsTo_of_le_mul`
and
{name (scope := "TauCeti.Analysis.PDE.Regularity.FlatBoundary.HigherOrderEstimate")}`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_mapsTo`).

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.3.2, Theorems 4 and 5.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff NNReal

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- *The global $`H^2` estimate up to a $`C^{1,1}` boundary, normalized by the ellipticity constant*
(Evans, §6.3.2, Theorem 4, for a $`C^2` boundary). Let $`\Omega` be a bounded open set with
$`C^{1,1}` boundary, described as in
{name}`TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_locallyLipschitz_fderiv_graph`, and
fix {lean}`ratio`, {lean}`M`, $`\beta` and $`\gamma`. There is a constant $`C`, depending only on
$`\Omega` and these numbers, with the following property. Let $`a` be uniformly elliptic on
$`\Omega` with constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` and $`K`-Lipschitz
on $`\Omega` in the operator norm of its bilinear forms, with $`K \le M \lambda`, and let $`b`, $`c`
be measurable with $`\|b\| \le \beta \lambda` and $`|c| \le \gamma \lambda` almost everywhere on
$`\Omega`. Then every weak solution $`u \in H^1_0(\Omega)` of the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = f` in $`\Omega`, $`u = 0`
on $`\partial\Omega`, with $`f \in L^2(\Omega)`,

is the first-order part of some $`w \in W^{2,2}(\Omega)` with

$`\|w\|_{W^{2,2}(\Omega)} \le C (\|u\|_{L^2(\Omega)} + \|f\|_{L^2(\Omega)} / \lambda)`.

The equation is invariant under dividing $`(a, b, c, f)` by $`\lambda`, which normalizes the
ellipticity constants to $`1` and $`\Lambda / \lambda`; so $`\lambda` and $`\Lambda` enter only
through $`\Lambda / \lambda`, while the coefficient bounds and the forcing are measured relative to
$`\lambda`. Compare
{name}`TauCeti.PDE.exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph`,
whose constant depends on $`\lambda`, $`\Lambda`, $`K`, $`\beta` and $`\gamma` separately. -/
theorem exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph_of_le_mul
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ Differentiable ℝ γ ∧
          LocallyLipschitz (fderiv ℝ γ) ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (ratio M beta gamma : ℝ) :
    ∃ C : ℝ, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
      {lam Lam : ℝ} {K : ℝ≥0},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) Omega → (K : ℝ) ≤ M * lam →
      AEStronglyMeasurable b (mu.restrict Omega) → AEStronglyMeasurable c (mu.restrict Omega) →
      (∀ᵐ x ∂mu.restrict Omega, ‖b x‖ ≤ beta * lam) →
      (∀ᵐ x ∂mu.restrict Omega, |c x| ≤ gamma * lam) →
      ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
        u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 2, Wkp.lowerOrder 1 w = u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖f‖ / lam) := by
  obtain ⟨C, hC⟩ := exists_lowerOrder_eq_and_norm_le_norm_value_of_locallyLipschitz_fderiv_graph
    (mu := mu) hΩ hbdry 1 ratio M.toNNReal beta gamma
  refine ⟨C, fun {a b c lam Lam K} ha hratio hK hKM hb hc hbβ hcγ {f u} hu0 hu => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (f := lam⁻¹ • f)
    (ha.inv_smul_of_le_mul hratio) (hK.matrixBilinearForm_inv_smul_of_le_mul hlam hKM)
    (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (hbβ.mono fun x hx => (norm_inv_smul_le_iff hlam).2 (hx.trans_eq (mul_comm _ _)))
    (hcγ.mono fun x hx => by
      rw [Pi.smul_apply, ← Real.norm_eq_abs, norm_inv_smul_le_iff hlam, Real.norm_eq_abs, mul_comm]
      exact hx)
    hu0 fun v =>
      energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹ (Lp.coeFn_smul lam⁻¹ f) (hu v)
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- *The global $`H^{m+2}` estimate up to a $`C^{m+2}` boundary, normalized by the ellipticity
constant* (Evans, §6.3.2, Theorem 5). Let $`m \ge 0` and let $`\Omega` be a bounded open set with
$`C^{m+2}` boundary, described as in
{name}`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`. Let {lean}`W` be
open with $`\operatorname{closure}(\Omega) \subseteq W`, and fix {lean}`ratio`, {lean}`A` and
{lean}`B`. There is a constant $`C \ge 0`, depending only on $`\Omega`, {lean}`W`, {lean}`m` and
these numbers, with the following property. Let $`a` be uniformly elliptic on $`\Omega` with
constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, with entries of class $`C^{m+1}`
on {lean}`W` whose derivatives of order at most $`m + 1` are bounded by $`A \lambda` on $`\Omega`,
and let the drift $`b` and the mass $`c` be of class $`C^m` on $`\Omega`, with derivatives of order
at most {lean}`m` bounded by $`B \lambda` there. Then every weak solution $`u \in H^1_0(\Omega)` of
the Dirichlet problem

$`-\partial_i(a^{ij} \partial_j u) + \langle b, \nabla u \rangle + c u = F` in $`\Omega`, $`u = 0`
on $`\partial\Omega`, with $`F \in W^{m,2}(\Omega)`,

is the value of some $`w \in W^{m+2,2}(\Omega)` with

$`\|w\|_{W^{m+2,2}(\Omega)} \le C (\|u\|_{L^2(\Omega)} + \|F\|_{W^{m,2}(\Omega)} / \lambda)`.

The equation is invariant under dividing $`(a, b, c, F)` by $`\lambda`, which normalizes the
ellipticity constants to $`1` and $`\Lambda / \lambda`; so $`\lambda` and $`\Lambda` enter only
through $`\Lambda / \lambda`, while the coefficient bounds and the forcing are measured relative to
$`\lambda`. Compare
{name}`TauCeti.PDE.exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph`, whose constant
depends on $`\lambda`, $`\Lambda`, {lean}`A` and {lean}`B` separately. -/
theorem exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph_of_le_mul
    {W : Opens (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι))) (m : ℕ)
    (hbdry : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)),
      ∃ (e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ),
        e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ (m + 2) γ ∧
          ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : closure (Omega : Set (EuclideanSpace ℝ ι)) ⊆ W) (ratio A B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
      {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ},
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam → Lam ≤ ratio * lam →
      (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
      (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
        ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A * lam) →
      ContDiffOn ℝ m b Omega → ContDiffOn ℝ m c Omega →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l b x‖ ≤ B * lam) →
      (∀ l ≤ m, ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖iteratedFDeriv ℝ l c x‖ ≤ B * lam) →
      ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2}, u ∈ w1p0Submodule mu Omega 2 →
        (∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
          ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
        ∃ w : Wkp mu Omega 2 (m + 2), Wkp.value (m + 2) w = W1p.value u ∧
          ‖w‖ ≤ C * (‖W1p.value u‖ + ‖F‖ / lam) := by
  obtain ⟨C, hC0, hC⟩ := exists_value_eq_value_and_norm_le_norm_value_of_contDiff_graph
    (mu := mu) hΩ m hbdry hW 1 ratio A B
  refine ⟨C, hC0,
    fun {a b c lam Lam} ha hratio hdiff hA hb hc hbB hcB {F u} hu0 hu => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hC (a := lam⁻¹ • a) (b := lam⁻¹ • b) (c := lam⁻¹ • c) (F := lam⁻¹ • F)
    (ha.inv_smul_of_le_mul hratio) (fun i j => (hdiff i j).const_smul lam⁻¹)
    (fun i j l hl x hx => by
      simp only [Pi.smul_apply, Matrix.smul_apply]
      rw [iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hA i j l hl x hx).trans_eq (mul_comm _ _))
    (hb.const_smul lam⁻¹) (hc.const_smul lam⁻¹)
    (fun l hl x hx => by
      rw [Pi.smul_def, iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hbB l hl x hx).trans_eq (mul_comm _ _))
    (fun l hl x hx => by
      rw [Pi.smul_def, iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hcB l hl x hx).trans_eq (mul_comm _ _)) hu0 fun v =>
      energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹ (Wkp.value_smul_ae m lam⁻¹ F)
        (hu v)
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-! ### The local estimates -/

section Local

variable {W : Opens (EuclideanSpace ℝ ι)}

/-- *The local $`H^2` estimate near a $`C^{1,1}` boundary portion, normalized by the ellipticity
constant.* Let $`\Omega` be open, and suppose that in rigid coordinates {lean}`e` centred at
$`x_0 = e^{-1} 0`, inside the normal cylinder of half-height {lean}`h₀` and radius {lean}`r₀`,
$`\Omega` is the region above the graph of a differentiable function {lean}`γ` with locally
Lipschitz derivative and {lean}`γ 0 = 0`. Let {lean}`W` be an open neighbourhood of $`x_0`, and fix
{lean}`ratio` and {lean}`M`. There are an open neighbourhood $`V` of $`x_0` and a constant $`C`,
depending only on these data, with the following property. Let $`a` be uniformly elliptic on
$`\Omega \cap W` with constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda` and
$`K`-Lipschitz on $`\Omega \cap W` in the operator norm of its bilinear forms, with
$`K \le M \lambda`, and let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) = f` in $`\Omega`, with $`f \in L^2(\Omega)`,

such that $`\psi u \in H^1_0(\Omega)` for every smooth $`\psi` compactly supported in {lean}`W`.
Then the restriction of $`u` to $`\Omega \cap V` is the first-order part of some
$`w \in W^{2,2}(\Omega \cap V)` with

$`\|w\|_{W^{2,2}(\Omega \cap V)} \le C (\|f\|_{L^2(\Omega)} / \lambda + \|u\|_{H^1(\Omega)})`.

The equation is invariant under dividing $`(a, f)` by $`\lambda`, which normalizes the ellipticity
constants to $`1` and $`\Lambda / \lambda`; so $`\lambda` and $`\Lambda` enter only through
$`\Lambda / \lambda`, while the Lipschitz constant and the forcing are measured relative to
$`\lambda`. Compare
{name}`TauCeti.PDE.exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph`,
whose neighbourhood and constant depend on $`\lambda`, $`\Lambda` and $`K` separately. -/
theorem exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph_of_le_mul
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : Differentiable ℝ γ) (hDγ : LocallyLipschitz (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (ratio M : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        Lam ≤ ratio * lam →
        LipschitzOnWith K (fun x => matrixBilinearForm (a x))
          ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) → (K : ℝ) ≤ M * lam →
        ∀ {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 2, Wkp.lowerOrder 1 w = W1p.restrictL inf_le_left u ∧
            ‖w‖ ≤ C * (‖f‖ / lam + ‖u‖) := by
  obtain ⟨V, hV, C, hC, hest⟩ :=
    exists_lowerOrder_eq_restrictL_and_norm_le_of_locallyLipschitz_fderiv_graph (mu := mu)
      hh₀ hr₀ hγ0 hγ hDγ hgraph hW 1 ratio M.toNNReal
  refine ⟨V, hV, C, hC, fun {a lam Lam K} ha hratio hK hKM {f u} hu hu0 => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hest (a := lam⁻¹ • a) (f := lam⁻¹ • f) (ha.inv_smul_of_le_mul hratio)
    (hK.matrixBilinearForm_inv_smul_of_le_mul hlam hKM)
    (fun v => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹
        (Lp.coeFn_smul lam⁻¹ f) (hu v)) hu0
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

/-- *The local $`H^{m+2}` estimate near a $`C^{m+2}` boundary portion, normalized by the ellipticity
constant.* Let $`m \ge 0` and let $`\Omega` be open, and suppose that in rigid coordinates {lean}`e`
centred at $`x_0 = e^{-1} 0`, inside the normal cylinder of half-height {lean}`h₀` and radius
{lean}`r₀`, $`\Omega` is the region above the graph of a $`C^{m+2}` function {lean}`γ` with
{lean}`γ 0 = 0`. Let {lean}`W` be an open neighbourhood of $`x_0`, and fix {lean}`ratio` and
{lean}`A`. There are an open neighbourhood $`V` of $`x_0` and a constant $`C`, depending only on
these data, with the following property. Let $`a` be uniformly elliptic on $`\Omega \cap W` with
constants $`\lambda \le \Lambda \le \mathrm{ratio} \cdot \lambda`, with entries of class $`C^{m+1}`
on {lean}`W` whose derivatives of order at most $`m + 1` are bounded by $`A \lambda` on
$`\Omega \cap W`. Let $`F \in W^{m,2}(\Omega)`, and let $`u \in H^1(\Omega)` be a weak solution of

$`-\partial_i(a^{ij} \partial_j u) = F` in $`\Omega`

such that $`\psi u \in H^1_0(\Omega)` for every smooth $`\psi` compactly supported in {lean}`W`.
Then the restriction of $`u` to $`\Omega \cap V` is the value of some
$`w \in W^{m+2,2}(\Omega \cap V)` with

$`\|w\|_{W^{m+2,2}(\Omega \cap V)} \le C (\|F\|_{W^{m,2}(\Omega)} / \lambda + \|u\|_{H^1(\Omega)})`.

The equation is invariant under dividing $`(a, F)` by $`\lambda`, which normalizes the ellipticity
constants to $`1` and $`\Lambda / \lambda`; so $`\lambda` and $`\Lambda` enter only through
$`\Lambda / \lambda`, while the coefficient bounds and the forcing are measured relative to
$`\lambda`. Compare
{name}`TauCeti.PDE.exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph`, whose
neighbourhood and constant depend on $`\lambda`, $`\Lambda` and {lean}`A` separately. -/
theorem exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph_of_le_mul (m : ℕ)
    {e : EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ} (hh₀ : 0 < h₀)
    (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ (m + 2) γ)
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Omega ↔ γ z.snd < z.fst))
    (hW : e.symm 0 ∈ W) (ratio A : ℝ) :
    ∃ V : Opens (EuclideanSpace ℝ ι), e.symm 0 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ},
        UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ W) a lam Lam →
        Lam ≤ ratio * lam →
        (∀ i j, ContDiffOn ℝ (m + 1) (fun x => a x i j) W) →
        (∀ i j l, l ≤ m + 1 → ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ W,
          ‖iteratedFDeriv ℝ l (fun y => a y i j) x‖ ≤ A * lam) →
        ∀ {F : Wkp mu Omega 2 m} {u : W1p mu Omega 2},
          (∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
            ∫ x in Omega, Wkp.value m F x * W1p.value (v : W1p mu Omega 2) x ∂mu) →
          (∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
            tsupport ψ ⊆ W → ∃ v : W1p0 mu Omega 2,
              W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega]
                fun x => ψ x * W1p.value u x) →
          ∃ w : Wkp mu (Omega ⊓ V) 2 (m + 2),
            Wkp.value (m + 2) w = W1p.value (W1p.restrictL inf_le_left u) ∧
            ‖w‖ ≤ C * (‖F‖ / lam + ‖u‖) := by
  obtain ⟨V, hV, C, hC, hest⟩ := exists_value_eq_value_restrictL_and_norm_le_of_contDiff_graph
    (mu := mu) m hh₀ hr₀ hγ0 hγ hgraph hW 1 ratio A
  refine ⟨V, hV, C, hC, fun {a lam Lam} ha hratio hdiff hA {F u} hu hu0 => ?_⟩
  have hlam := ha.pos
  obtain ⟨w, hw, hle⟩ := hest (a := lam⁻¹ • a) (F := lam⁻¹ • F) (ha.inv_smul_of_le_mul hratio)
    (fun i j => (hdiff i j).const_smul lam⁻¹)
    (fun i j l hl x hx => by
      simp only [Pi.smul_apply, Matrix.smul_apply]
      rw [iteratedFDeriv_fun_const_smul_apply, norm_inv_smul_le_iff hlam]
      exact (hA i j l hl x hx).trans_eq (mul_comm _ _))
    (fun v => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_integral_mul_of_eq lam⁻¹
        (Wkp.value_smul_ae m lam⁻¹ F) (hu v)) hu0
  refine ⟨w, hw, hle.trans_eq ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_eq_div]

end Local

end TauCeti.PDE
