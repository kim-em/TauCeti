/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schauder estimates for divergence-form equations, normalized by $`\lambda`

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary, given
by rigid graph charts at its frontier points, and consider weak solutions of

$`-\partial_i(a^{ij} \partial_j u) + c u = f - \operatorname{div} G` in $`\Omega`

with $`a` uniformly elliptic and $`\alpha`-Hölder on $`\operatorname{closure}(\Omega)`, $`G`
$`\alpha`-Hölder on $`\operatorname{closure}(\Omega)` and $`f \in L^q(\Omega)`. The global
$`C^{1,\beta}` estimates ({name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded` for
zero boundary values,
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule` with boundary
values, and
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass` with a
zero-order term) have constants depending on the ellipticity constants $`\lambda`, $`\Lambda`, on a
bound $`M` for the Hölder constant $`K_a` of $`a` and on a bound $`\Gamma` for $`|c|` separately.

Dividing $`a`, $`c`, $`f` and $`G` by $`\lambda > 0` does not change the weak solutions, and turns
the ellipticity constants into $`1` and $`\Lambda / \lambda`. So the estimates are invariant under
$`a \mapsto a / \lambda`: they hold with a constant depending on $`\lambda` and $`\Lambda` only
through a bound $`\operatorname{ratio}` for $`\Lambda / \lambda`, once the coefficients and the data
are measured relative to $`\lambda`, that is, $`K_a \le M \lambda`, $`|c| \le \Gamma \lambda`, and
$`K_G` and $`\|f\|_{L^q(\Omega)}` enter divided by $`\lambda`. With
$`Q = (K_G + \|f\|_{L^q(\Omega)}) / \lambda`, the gradient of a solution agrees almost everywhere
with a function $`\beta`-Hölder on $`\operatorname{closure}(\Omega)`, with Hölder constant and
supremum at most

* $`C (Q + \|u\|_{H^1(\Omega)})` for $`u \in H^1_0(\Omega)` and $`c = 0`
  ({forward}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`);
* $`C (Q + \|u - g\|_{H^1(\Omega)} + K_g + M_g)` for $`u - g \in H^1_0(\Omega)` and $`c = 0`, where
  $`\nabla g` agrees almost everywhere with a field $`\alpha`-Hölder with constant $`K_g` and
  bounded by $`M_g` on $`\operatorname{closure}(\Omega)`
  ({forward}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_le_mul`);
* $`C (Q + \|u - g\|_{H^1(\Omega)} + K_g + M_g + \|u\|_{L^{\infty}(\Omega)})` with a bounded
  measurable zero-order term $`c`, for essentially bounded $`u`
  ({forward}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul`).

The boundary datum $`g` is not divided by $`\lambda`: it is part of the solution, not of the
equation, and its terms scale like $`u`. The interior estimate on balls has the same normalized form
({name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_ball_and_mul_norm_le_of_le_mul`).
So does the interior estimate on a set $`S` whose $`R`-thickening $`S_R` lies in $`\Omega`, with
$`a` elliptic on $`S`, $`K_a R^{\alpha} \le M \lambda` and the data term
$`(K_G R^{\alpha-\beta} + R^{1-(n+1)/q-\beta} \|f\|_{L^q(S_R)}) / \lambda`, in the theorem
{forward (full := TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_memLp_of_le_mul)}`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_memLp_of_le_mul`
of the namespace TauCeti.PDE, and with the data term $`K_G / \lambda` for $`f = 0` and
$`\beta = \alpha`
({forward}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_le_mul`).

The local boundary estimates from which the global ones are assembled are normalized in the same
way, with the coefficient hypotheses taken only near the boundary piece in question:

* up to a flat boundary, for $`S` in a closed half-space with $`R`-thickening $`S_R`, with
  $`K_a R^{\alpha} \le M \lambda` and the data term
  $`(K_G R^{\alpha-\beta} + R^{1-(n+1)/q-\beta} \|f\|_{L^q(S_R \cap H)}) / \lambda`, in the theorem
  {forward (full := TauCeti.PDE.exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp_of_le_mul)}`exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp_of_le_mul`
  of the namespace TauCeti.PDE, and with the data term $`K_G / \lambda` for $`f = 0` and
  $`\beta = \alpha`
  ({forward (full := TauCeti.PDE.exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_le_mul)}`exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_le_mul`);
* near a boundary point where $`\Omega` is the region above a $`C^{1,\alpha}` graph, for solutions
  on any open $`W` containing a ball around the point
  ({forward}`TauCeti.PDE.exists_holderOnWith_gradient_of_graph_of_le_mul`);
* near a frontier point of a bounded $`\Omega`, for $`u \in H^1_0(\Omega)`
  ({forward}`TauCeti.PDE.exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_le_mul`).

Each estimate is reduced to its counterpart for the ellipticity constants $`1` and
$`\operatorname{ratio}` by one rescaling of the coefficients and data, or is the case $`f = 0` of
another normalized estimate.

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorem 8.32 (the interior $`C^{1,\alpha}` estimate) and
  Theorem 8.33 (the global $`C^{1,\alpha}` estimate).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Gradient InnerProductSpace Distributions

namespace TauCeti

namespace PDE

variable {n : ℕ}

/-- The hypotheses of the Schauder estimates for $`(a, c, f, G)` with ellipticity constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda`, $`K_a t \le M \lambda` and
$`|c| \le \Gamma \lambda` give those for
$`(\lambda^{-1} a, \lambda^{-1} c, \lambda^{-1} f, \lambda^{-1} G)` with constants $`1`,
{lean}`ratio`, {lean}`M` and {lean}`Γ`, and every data term $`K_G A + B \|f\|_{L^q(T)}` of the
normalized equation is that of the original one divided by $`\lambda`. Here {lean}`L` is the set on
which {lean}`a` is uniformly elliptic, {lean}`K` the set carrying the Hölder hypotheses, {lean}`T`
the set on which {lean}`f` is integrable, and {lean}`V` the open set on which the equation holds. -/
private theorem normalized_hypotheses {α : ℝ≥0} {q : ℝ≥0∞} {ratio M Γ t lam Lam : ℝ}
    {L K T : Set (EuclideanSpace ℝ (Fin (n + 1)))} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume V 2}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Ka KG : ℝ≥0}
    (h : UniformlyEllipticOn L a lam Lam) (hratio : Lam ≤ ratio * lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) K)
    (hKaM : (Ka : ℝ) * t ≤ M * lam)
    (hcΓ : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ Γ * lam)
    (hKG : HolderOnWith KG α G K) (hf : MemLp f q (volume.restrict T))
    (hu : ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume V 2 φ) =
      (∫ x in V, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in V, f x * φ x) :
    UniformlyEllipticOn L (lam⁻¹ • a) 1 ratio ∧
      HolderOnWith (Ka * ‖lam⁻¹‖₊) α (fun x => matrixBilinearForm ((lam⁻¹ • a) x)) K ∧
      ((Ka * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) * t ≤ M ∧
      (∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖(lam⁻¹ • c) x‖ ≤ Γ) ∧
      HolderOnWith (KG * ‖lam⁻¹‖₊) α (lam⁻¹ • G) K ∧
      MemLp (lam⁻¹ • f) q (volume.restrict T) ∧
      (∀ φ : 𝓓(V, ℝ),
        energyFormH1 (lam⁻¹ • a) 0 (lam⁻¹ • c) u (W1p.ofTestFunctionₗ volume V 2 φ) =
          (∫ x in V, ⟪(lam⁻¹ • G) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in V, (lam⁻¹ • f) x * φ x) ∧
      ∀ A B : ℝ, ((KG * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) * A +
          B * (eLpNorm (lam⁻¹ • f) q (volume.restrict T)).toReal =
        ((KG : ℝ) * A + B * (eLpNorm f q (volume.restrict T)).toReal) / lam := by
  have hlam := h.pos
  have hnorm : ‖lam⁻¹‖ = lam⁻¹ := Real.norm_of_nonneg (inv_nonneg.2 hlam.le)
  refine ⟨h.inv_smul_of_le_mul hratio, hKa.matrixBilinearForm_const_smul lam⁻¹,
    coe_mul_nnnorm_inv_mul_le_of_le_mul hlam hKaM, fun x hx => ?_, hKG.smul lam⁻¹,
    hf.const_smul lam⁻¹, fun φ => by
      simpa only [smul_zero] using energyFormH1_smul_coefficients_eq_of_eq lam⁻¹ (hu φ),
    fun A B => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm, inv_mul_le_iff₀ hlam, mul_comm]
    exact hcΓ x hx
  · rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm, NNReal.coe_mul, coe_nnNorm, hnorm]
    field_simp

/-- {name}`normalized_hypotheses` with $`K_a \le M \lambda` and the data term
$`K_G + \|f\|_{L^q(T)}`. -/
private theorem normalized_hypotheses_one {α : ℝ≥0} {q : ℝ≥0∞} {ratio M Γ lam Lam : ℝ}
    {K T : Set (EuclideanSpace ℝ (Fin (n + 1)))} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {u : W1p volume V 2}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Ka KG : ℝ≥0}
    (h : UniformlyEllipticOn K a lam Lam) (hratio : Lam ≤ ratio * lam)
    (hKa : HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) K)
    (hKaM : (Ka : ℝ) ≤ M * lam)
    (hcΓ : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖c x‖ ≤ Γ * lam)
    (hKG : HolderOnWith KG α G K) (hf : MemLp f q (volume.restrict T))
    (hu : ∀ φ : 𝓓(V, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume V 2 φ) =
      (∫ x in V, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in V, f x * φ x) :
    UniformlyEllipticOn K (lam⁻¹ • a) 1 ratio ∧
      HolderOnWith (Ka * ‖lam⁻¹‖₊) α (fun x => matrixBilinearForm ((lam⁻¹ • a) x)) K ∧
      ((Ka * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) ≤ M ∧
      (∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))), ‖(lam⁻¹ • c) x‖ ≤ Γ) ∧
      HolderOnWith (KG * ‖lam⁻¹‖₊) α (lam⁻¹ • G) K ∧
      MemLp (lam⁻¹ • f) q (volume.restrict T) ∧
      (∀ φ : 𝓓(V, ℝ),
        energyFormH1 (lam⁻¹ • a) 0 (lam⁻¹ • c) u (W1p.ofTestFunctionₗ volume V 2 φ) =
          (∫ x in V, ⟪(lam⁻¹ • G) x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in V, (lam⁻¹ • f) x * φ x) ∧
      ((KG * ‖lam⁻¹‖₊ : ℝ≥0) : ℝ) + (eLpNorm (lam⁻¹ • f) q (volume.restrict T)).toReal =
        ((KG : ℝ) + (eLpNorm f q (volume.restrict T)).toReal) / lam := by
  obtain ⟨hell, hKa', hKaM', hcΓ', hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses (t := 1) h hratio hKa (by rwa [mul_one]) hcΓ hKG hf hu
  refine ⟨hell, hKa', by rwa [mul_one] at hKaM', hcΓ', hKG', hf', hu', ?_⟩
  simpa only [mul_one, one_mul] using hQ 1 1

/-- *The global Schauder estimate for divergence-form equations, normalized by the ellipticity
constant.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}`
boundary: for every frontier point $`x` there are rigid coordinates $`e` with $`e(x) = 0` in which,
inside a normal cylinder, {lean}`Ω` is the region above the graph of a $`C^1` function $`\gamma`
with $`\gamma 0 = 0` and {lean}`α`-Hölder derivative. Let $`0 < \beta < 1` with $`\beta \le \alpha`,
let $`2 \le q \le \infty` and $`\beta \le 1 - (n + 1) / q`, and fix {lean}`ratio` and {lean}`M`.
There is a constant $`C`, depending only on {lean}`Ω`, its charts, {lean}`n`, {lean}`α`, {lean}`β`,
{lean}`q`, {lean}`ratio` and {lean}`M`, with the following property.

Let $`a` be uniformly elliptic on $`\operatorname{closure}(\Omega)` with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and {lean}`α`-Hölder there with
constant $`K_a \le M \lambda`, let $`G` be {lean}`α`-Hölder on $`\operatorname{closure}(\Omega)`
with constant $`K_G`, let $`f \in L^q(\Omega)`, and let $`u \in H^1_0(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G`, that is
$`\int_{\Omega} \langle a \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi`
for every test function $`\varphi`. Then $`\nabla u` agrees almost everywhere on {lean}`Ω` with a
function that is {lean}`β`-Hölder on $`\operatorname{closure}(\Omega)` with constant $`C Q` and
bounded there by $`C Q`, where $`Q = (K_G + \|f\|_{L^q(\Omega)}) / \lambda + \|u\|_{H^1(\Omega)}`.

Compare {name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded`, whose constant
depends on $`\lambda`, $`\Lambda` and a bound for $`K_a` separately. -/
theorem exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (Ω : Set _)] g ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u‖)).toNNReal β g (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _),
          ‖g y‖ ≤ C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u‖) := by
  obtain ⟨C, hC, H⟩ :=
    exists_holderOnWith_gradient_closure_of_isBounded hβ hβ1 hβα hq hβq hΩ hchart 1 ratio M
  refine ⟨C, hC, fun {u a G f Ka KG lam Lam} hell hratio hKa hKaM hKG hf hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses_one (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨g, hg, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

/-- *The global $`C^{1,\beta}` estimate with boundary values, normalized by the ellipticity
constant.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}`
boundary, given by rigid graph charts at its frontier points as in
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`, let
$`0 < \beta < 1` with $`\beta \le \alpha`, let $`2 \le q` with $`\beta \le 1 - (n + 1) / q`, and fix
{lean}`ratio` and {lean}`M`. There is a constant $`C`, depending only on {lean}`Ω`, its charts,
{lean}`n`, {lean}`α`, {lean}`β`, {lean}`q`, {lean}`ratio` and {lean}`M`, with the following
property.

Let $`u, g \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and let $`u` solve
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly in {lean}`Ω`, tested against
test functions. Suppose that on $`\operatorname{closure}(\Omega)` the coefficient $`a` is uniformly
elliptic with constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and
{lean}`α`-Hölder with constant $`K_a \le M \lambda`, $`G` is {lean}`α`-Hölder with constant $`K_G`,
and $`\nabla g` agrees almost everywhere on {lean}`Ω` with a field $`Dg` that is {lean}`α`-Hölder
with constant $`K_g` and bounded by $`M_g`; let $`f \in L^q(\Omega)`. Then $`\nabla u` agrees almost
everywhere on {lean}`Ω` with a function that is {lean}`β`-Hölder on
$`\operatorname{closure}(\Omega)`, with Hölder constant and supremum at most
$`C ((K_G + \|f\|_{L^q(\Omega)}) / \lambda + \|u - g\|_{H^1(\Omega)} + K_g + M_g)`.

Compare {name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`, whose
constant depends on $`\lambda`, $`\Lambda` and a bound for $`K_a` separately. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1)
    (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u - g‖ + Kg + Mg)).toNNReal β h (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule hβ hβ1 hβα
    hq hβq hΩ hchart 1 ratio M
  refine ⟨C, hC, fun {u g a G Dg f Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hKG hf hug hDg hDgK
    hDgM hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses_one (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨h, hh, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hug hDg hDgK hDgM hu'
  rw [hQ] at hK hM
  exact ⟨h, hh, hK, hM⟩

/-- *The global $`C^{1,\beta}` estimate with a zero-order term, normalized by the ellipticity
constant.* Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}`
boundary, given by rigid graph charts at its frontier points as in
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_isBounded_of_le_mul`, let
$`0 < \beta < 1` with $`\beta \le \alpha`, let $`2 \le q` with $`\beta \le 1 - (n + 1) / q`, and fix
{lean}`ratio`, {lean}`M` and {lean}`Γ`. There is a constant $`C`, depending only on {lean}`Ω`, its
charts, {lean}`n`, {lean}`α`, {lean}`β`, {lean}`q`, {lean}`ratio`, {lean}`M` and {lean}`Γ`, with the
following property.

Let $`u, g \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and let $`u` solve
$`-\partial_i(a^{ij} \partial_j u) + c u = f - \operatorname{div} G` weakly in {lean}`Ω`, tested
against test functions. Suppose that on $`\operatorname{closure}(\Omega)` the coefficient $`a` is
uniformly elliptic with constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and
{lean}`α`-Hölder with constant $`K_a \le M \lambda`, $`G` is {lean}`α`-Hölder with constant $`K_G`,
and $`\nabla g` agrees almost everywhere on {lean}`Ω` with a field $`Dg` that is {lean}`α`-Hölder
with constant $`K_g` and bounded by $`M_g`; let $`c` be measurable with $`|c| \le \Gamma \lambda` on
{lean}`Ω`, let $`f \in L^q(\Omega)`, and let $`u` be essentially bounded. Then $`\nabla u` agrees
almost everywhere on {lean}`Ω` with a function that is {lean}`β`-Hölder on
$`\operatorname{closure}(\Omega)`, with Hölder constant and supremum at most
$`C ((K_G + \|f\|_{L^q(\Omega)}) / \lambda + \|u - g\|_{H^1(\Omega)} + K_g + M_g + \|u\|_{L^\infty(\Omega)})`.

No sign condition on $`c` is needed. Compare
{name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass`, whose
constant depends on $`\lambda`, $`\Lambda`, a bound for $`K_a` and a bound for $`|c|` separately. -/
theorem exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass_of_le_mul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β)
    (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (γ : E → ℝ) (h₀ r₀ : ℝ)
        (Kγ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ γ 0 = 0 ∧ ContDiff ℝ 1 γ ∧
        HolderWith Kγ α (fderiv ℝ γ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst))
    (ratio M Γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u g : W1p volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {c f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
      {G Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {Ka KG Kg Mg : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → AEStronglyMeasurable c (volume.restrict (Ω : Set _)) →
      (∀ x ∈ (Ω : Set _), ‖c x‖ ≤ Γ * lam) → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      u - g ∈ w1p0Submodule volume Ω 2 →
      ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
      HolderOnWith Kg α Dg (closure (Ω : Set _)) → (∀ y ∈ closure (Ω : Set _), ‖Dg y‖ ≤ Mg) →
      MemLp (W1p.value u) ⊤ (volume.restrict (Ω : Set _)) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
        HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u - g‖ + Kg + Mg +
            (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal)).toNNReal β h
          (closure (Ω : Set _)) ∧
        ∀ y ∈ closure (Ω : Set _), ‖h y‖ ≤
          C * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u - g‖ + Kg +
            Mg + (eLpNorm (W1p.value u) ⊤ (volume.restrict (Ω : Set _))).toReal) := by
  obtain ⟨C, hC, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule_of_mass hβ
    hβ1 hβα hq hβq hΩ hchart 1 ratio M Γ
  refine ⟨C, hC, fun {u g a c f G Dg Ka KG Kg Mg lam Lam} hell hratio hKa hKaM hc hcΓ hKG hf hug
    hDg hDgK hDgM huinf hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', hcΓ', hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses_one hell hratio hKa hKaM hcΓ hKG hf hu
  obtain ⟨h, hh, hK, hM⟩ :=
    H hell' hKa' hKaM' (hc.const_smul lam⁻¹) hcΓ' hKG' hf' hug hDg hDgK hDgM huinf hu'
  rw [hQ] at hK hM
  exact ⟨h, hh, hK, hM⟩

/-! ### The interior estimates on a thickening -/

/-- *The interior Schauder estimate on a thickening, normalized by the ellipticity constant.* Let
$`0 < \beta < 1` with $`\beta \le \alpha`, let $`2 \le q \le \infty` and
$`\beta \le 1 - (n + 1) / q`, where $`(n + 1) / \infty = 0`, and fix {lean}`ratio` and {lean}`M`.
There is a constant $`C`, depending only on {lean}`n`, {lean}`α`, {lean}`β`, {lean}`q`,
{lean}`ratio` and {lean}`M`, such that the following holds. Let $`\Omega \subseteq \mathbb{R}^{n+1}`
be open and let $`u \in H^1(\Omega)` be a weak solution of
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` in $`\Omega`. Let $`S` be a set whose
open $`R`-thickening $`S_R` lies in $`\Omega`, let $`a` be uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` at the points of $`S`, let $`a` and
$`G` be {lean}`α`-Hölder on $`S_R` with constants $`K_a` and $`K_G`, where
$`K_a R^{\alpha} \le M \lambda`, and let $`f \in L^q(S_R)`. Then the precise representative of
$`\nabla u` is {lean}`β`-Hölder on $`S`, with constant

$`C ((K_G R^{\alpha-\beta} + R^{1-(n+1)/q-\beta} \|f\|_{L^q(S_R)}) / \lambda + R^{-(n+1)/2-\beta} \|\nabla u\|_{L^2(\Omega)})`.

Compare
{name}`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp`
in the namespace TauCeti.PDE, whose constant depends on $`\lambda`, $`\Lambda` and a bound for
$`K_a R^{\alpha}` separately. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_memLp_of_le_mul
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R lam Lam : ℝ},
      UniformlyEllipticOn S a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam →
      MemLp f q (volume.restrict (thickening R S)) →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        (∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Omega, f x * φ x) →
      0 < R → thickening R S ⊆ Omega →
        HolderOnWith (C * ((KG * R ^ ((α : ℝ) - β) +
            R ^ (1 - ((n : ℝ) + 1) / q.toReal - β) *
              (eLpNorm f q (volume.restrict (thickening R S))).toReal) / lam +
            R ^ (-(((n : ℝ) + 1) / 2 + β)) * ‖W1p.gradient u‖)).toNNReal β
          (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) hβ hβ1 hβα hq hβq (lam := 1) (Lam := ratio) (M := M)
  refine ⟨C, hC, fun {Omega u a G f Ka KG S R lam Lam} hell hratio hKa hKG hM hf hu hR hRS => ?_⟩
  obtain ⟨hell', hKa', hM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses (Γ := 0) hell hratio hKa hM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  have h := hmain hell' hKa' hKG' hM' hf' hu' hR hRS
  rwa [hQ] at h

/-- *The interior Schauder estimate on a thickening with no scalar datum, normalized by the
ellipticity constant.* Let $`0 < \alpha < 1` and fix {lean}`ratio` and {lean}`M`. There is a
constant $`C`, depending only on {lean}`n`, {lean}`α`, {lean}`ratio` and {lean}`M`, such that the
following holds. Let $`\Omega \subseteq \mathbb{R}^{n+1}` be open and let $`u \in H^1(\Omega)` be a
weak solution of $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` in $`\Omega`. Let $`S`
be a set whose open $`R`-thickening lies in $`\Omega`, let $`a` be uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` at the points of $`S`, and let $`a`
and $`G` be {lean}`α`-Hölder on the $`R`-thickening of $`S` with constants $`K_a` and $`K_G`, where
$`K_a R^{\alpha} \le M \lambda`. Then the precise representative of $`\nabla u` is {lean}`α`-Hölder
on $`S`, with constant $`C (K_G / \lambda + R^{-(n+1)/2-\alpha} \|\nabla u\|_{L^2(\Omega)})`.

This is the case $`f = 0`, $`q = \infty`, $`\beta = \alpha` of
{name}`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_memLp_of_le_mul`.
Compare
{name}`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm` in the
namespace TauCeti.PDE, whose constant depends on $`\lambda`, $`\Lambda` and a bound for
$`K_a R^{\alpha}` separately. -/
theorem exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume Omega 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {Ka KG : ℝ≥0}
      {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R lam Lam : ℝ},
      UniformlyEllipticOn S a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam →
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in Omega, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      0 < R → thickening R S ⊆ Omega →
        HolderOnWith (C * (KG / lam + R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖)).toNNReal
          α (preciseRepresentative volume
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  -- The datum is `f = 0`, which lies in `L^∞`.
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_of_memLp_of_le_mul
      (n := n) hα hα1 le_rfl le_top (by simpa using hα1.le) (ratio := ratio) (M := M)
  refine ⟨C, hC, fun hell hratio haK hGK hM hu hR hRS => ?_⟩
  have h' := h hell hratio haK hGK hM (f := 0) MemLp.zero
    (fun φ => by rw [hu φ, Pi.zero_def]; simp only [zero_mul, integral_zero, add_zero]) hR hRS
  simpa only [sub_self, Real.rpow_zero, mul_one, eLpNorm_zero, ENNReal.toReal_zero, mul_zero,
    add_zero] using h'

/-! ### The local estimates at the boundary -/

/-- *The Schauder estimate up to a flat boundary, normalized by the ellipticity constant.* Let
$`0 < \beta < 1` with $`\beta \le \alpha`, let $`2 \le q \le \infty` and
$`\beta \le 1 - (n + 1) / q`, where $`(n + 1) / \infty = 0`, and fix {lean}`ratio` and {lean}`M`.
There is a constant $`C`, depending only on {lean}`n`, {lean}`α`, {lean}`β`, {lean}`q`,
{lean}`ratio` and {lean}`M`, such that the following holds. Let
$`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and let $`u \in H^1(U)` vanish on
$`U \setminus H` and solve $`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly on
$`U \cap H`. Let $`S` be a subset of the closed half-space whose open $`R`-thickening $`S_R` lies in
$`U`, let $`a` be uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` on $`S_R`, let $`a` and $`G` be
{lean}`α`-Hölder on $`S_R` with constants $`K_a` and $`K_G`, where $`K_a R^{\alpha} \le M \lambda`,
and let $`f \in L^q(S_R \cap H)`. Then the precise representative of $`\nabla u` with respect to the
Lebesgue measure on $`H` is {lean}`β`-Hölder on $`S`, with constant

$`C ((K_G R^{\alpha-\beta} + R^{1-(n+1)/q-\beta} \|f\|_{L^q(S_R \cap H)}) / \lambda + R^{-(n+1)/2-\beta} \|\nabla u\|_{L^2(U)})`.

Compare
{name}`TauCeti.PDE.exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp`,
whose constant depends on $`\lambda`, $`\Lambda` and a bound for $`K_a R^{\alpha}` separately. -/
theorem
    exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp_of_le_mul
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume U 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
      {Ka KG : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R lam Lam : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (∀ x ∈ S, c₀ ≤ ⟪x, ν⟫_ℝ) →
      UniformlyEllipticOn (thickening R S) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam →
      MemLp f q (volume.restrict (thickening R S ∩ H)) →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ φ : 𝓓(U ⊓ H, ℝ), energyFormH1 a 0 0 (W1p.restrictL inf_le_left u)
          (W1p.ofTestFunctionₗ volume (U ⊓ H) 2 φ) =
        (∫ x in U ⊓ H, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in U ⊓ H, f x * φ x) →
      0 < R → thickening R S ⊆ U →
        HolderOnWith (C * ((KG * R ^ ((α : ℝ) - β) +
            R ^ (1 - ((n : ℝ) + 1) / q.toReal - β) *
              (eLpNorm f q (volume.restrict (thickening R S ∩ H))).toReal) / lam +
            R ^ (-(((n : ℝ) + 1) / 2 + β)) * ‖W1p.gradient u‖)).toNNReal β
          (preciseRepresentative (volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  obtain ⟨C, hC, hmain⟩ :=
    exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp (n := n)
      hβ hβ1 hβα hq hβq (lam := 1) (Lam := ratio) (M := M)
  refine ⟨C, hC, fun {U H u a G f ν c₀ Ka KG S R lam Lam} hν hH hS hell hratio hKa hKG hM hf hu0
    hu hR hRS => ?_⟩
  obtain ⟨hell', hKa', hM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses (Γ := 0) hell hratio hKa hM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  have h := hmain hν hH hS hell' hKa' hKG' hM' hf' hu0 hu' hR hRS
  rwa [hQ] at h

/-- *The Schauder estimate up to a flat boundary with no scalar datum, normalized by the ellipticity
constant.* Let $`0 < \alpha < 1` and fix {lean}`ratio` and {lean}`M`. There is a constant $`C`,
depending only on {lean}`n`, {lean}`α`, {lean}`ratio` and {lean}`M`, such that the following holds.
Let $`H = \{x \mid c_0 < \langle x, \nu \rangle\}` with $`\nu \ne 0`, and let $`u \in H^1(U)` vanish
on $`U \setminus H` and solve $`-\partial_i(a^{ij} \partial_j u) = -\operatorname{div} G` weakly on
$`U \cap H`. Let $`S` be a subset of the closed half-space whose open $`R`-thickening $`S_R` lies in
$`U`, let $`a` be uniformly elliptic with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` on $`S_R`, and let $`a` and $`G` be
{lean}`α`-Hölder on $`S_R` with constants $`K_a` and $`K_G`, where $`K_a R^{\alpha} \le M \lambda`.
Then the precise representative of $`\nabla u` with respect to the Lebesgue measure on $`H` is
{lean}`α`-Hölder on $`S`, with constant
$`C (K_G / \lambda + R^{-(n+1)/2-\alpha} \|\nabla u\|_{L^2(U)})`.

This is the case $`f = 0`, $`q = \infty`, $`\beta = \alpha` of
{name}`exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp_of_le_mul`.
Compare
{name}`exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_matrixBilinearForm`
in the namespace TauCeti.PDE, whose constant depends on $`\lambda`, $`\Lambda` and a bound for
$`K_a R^{\alpha}` separately. -/
theorem exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_le_mul
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {ratio M : ℝ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U H : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
      {u : W1p volume U 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {ν : EuclideanSpace ℝ (Fin (n + 1))} {c₀ : ℝ}
      {Ka KG : ℝ≥0} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {R lam Lam : ℝ},
      ν ≠ 0 → (∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ) → (∀ x ∈ S, c₀ ≤ ⟪x, ν⟫_ℝ) →
      UniformlyEllipticOn (thickening R S) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (thickening R S) →
      HolderOnWith KG α G (thickening R S) → (Ka : ℝ) * R ^ (α : ℝ) ≤ M * lam →
      (∀ᵐ x ∂volume.restrict U, x ∉ H → W1p.value u x = 0) →
      (∀ φ : 𝓓(U ⊓ H, ℝ), energyFormH1 a 0 0 (W1p.restrictL inf_le_left u)
          (W1p.ofTestFunctionₗ volume (U ⊓ H) 2 φ) =
        ∫ x in U ⊓ H, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) →
      0 < R → thickening R S ⊆ U →
        HolderOnWith (C * (KG / lam + R ^ (-(((n : ℝ) + 1) / 2 + α)) * ‖W1p.gradient u‖)).toNNReal
          α (preciseRepresentative (volume.restrict (H : Set (EuclideanSpace ℝ (Fin (n + 1)))))
            (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))))
          S := by
  -- The datum is `f = 0`, which lies in `L^∞`.
  obtain ⟨C, hC, h⟩ :=
    exists_holderOnWith_preciseRepresentative_restrict_gradient_of_holderOnWith_of_memLp_of_le_mul
      (n := n) hα hα1 le_rfl le_top (by simpa using hα1.le) (ratio := ratio) (M := M)
  refine ⟨C, hC, fun hν hH hS hell hratio haK hGK hM hu0 hu hR hRS => ?_⟩
  have h' := h hν hH hS hell hratio haK hGK hM (f := 0) MemLp.zero hu0
    (fun φ => by rw [hu φ, Pi.zero_def]; simp only [zero_mul, integral_zero, add_zero]) hR hRS
  simpa only [sub_self, Real.rpow_zero, mul_one, eLpNorm_zero, ENNReal.toReal_zero, mul_zero,
    add_zero] using h'

/-- *The Schauder estimate near a $`C^{1,\alpha}` boundary, normalized by the ellipticity constant.*
Suppose that in rigid coordinates {lean}`e` centred at $`x_0 = e^{-1} 0`, inside the normal cylinder
of half-height {lean}`h₀` and radius {lean}`r₀`, the open set {lean}`Ω` is the region above the
graph of a $`C^1` function {lean}`γ` with {lean}`γ 0 = 0` and {lean}`α`-Hölder derivative. Let
$`0 < \beta < 1` with $`\beta \le \alpha`, let $`2 \le q \le \infty` and
$`\beta \le 1 - (n + 1) / q`, and fix {lean}`ratio` and {lean}`M`. There are radii
$`\rho, \rho' > 0` and a constant $`C`, depending only on the chart, {lean}`n`, {lean}`α`,
{lean}`β`, {lean}`q`, {lean}`ratio` and {lean}`M`, such that for every open
$`W \supseteq B(x_0, \rho)` and every $`u \in H^1(W)` vanishing on $`W \setminus \Omega` and solving
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` weakly on $`W \cap \Omega`, where on
$`\operatorname{closure}(\Omega) \cap B(x_0, \rho)` the coefficient $`a` is uniformly elliptic with
constants $`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and {lean}`α`-Hölder with
constant $`K_a \le M \lambda`, the field $`G` is {lean}`α`-Hölder with constant $`K_G`, and
$`f \in L^q(\Omega \cap B(x_0, \rho))`, the gradient $`\nabla u` agrees almost everywhere on
$`\Omega \cap B(x_0, \rho')` with a function that is {lean}`β`-Hölder on
$`\operatorname{closure}(\Omega) \cap B(x_0, \rho')` with constant $`C Q` and bounded there by
$`C Q`, where $`Q = (K_G + \|f\|_{L^q(\Omega \cap B(x_0, \rho))}) / \lambda + \|u\|_{H^1(W)}`.

Compare {name}`TauCeti.PDE.exists_holderOnWith_gradient_of_graph`, whose constant depends on
$`\lambda`, $`\Lambda` and a bound for $`K_a` separately. -/
theorem exists_holderOnWith_gradient_of_graph_of_le_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞}
    (hq : 2 ≤ q) (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {γ : E → ℝ} {h₀ r₀ : ℝ}
    (hh₀ : 0 < h₀) (hr₀ : 0 < r₀) (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ 1 γ) {Kγ : ℝ≥0}
    (hγK : HolderWith Kγ α (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst)) (ratio M : ℝ) :
    ∃ ρ ρ' C : ℝ, 0 < ρ ∧ 0 < ρ' ∧ 0 ≤ C ∧
      ∀ {W : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {u : W1p volume W 2}
        {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG : ℝ≥0} {lam Lam : ℝ},
        ball (e.symm 0) ρ ⊆ W →
        UniformlyEllipticOn (closure (Ω : Set _) ∩ ball (e.symm 0) ρ) a lam Lam →
        Lam ≤ ratio * lam →
        HolderOnWith Ka α (fun x => matrixBilinearForm (a x))
          (closure (Ω : Set _) ∩ ball (e.symm 0) ρ) → (Ka : ℝ) ≤ M * lam →
        HolderOnWith KG α G (closure (Ω : Set _) ∩ ball (e.symm 0) ρ) →
        MemLp f q (volume.restrict ((Ω : Set _) ∩ ball (e.symm 0) ρ)) →
        (∀ᵐ x ∂volume.restrict W, x ∉ Ω → W1p.value u x = 0) →
        (∀ φ : 𝓓(W ⊓ Ω, ℝ), energyFormH1 a 0 0 (W1p.restrictL inf_le_left u)
            (W1p.ofTestFunctionₗ volume (W ⊓ Ω) 2 φ) =
          (∫ x in W ⊓ Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
            ∫ x in W ⊓ Ω, f x * φ x) →
        ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
          (W1p.gradient u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
            =ᵐ[volume.restrict ((Ω : Set _) ∩ ball (e.symm 0) ρ')] g ∧
          HolderOnWith (C * ((KG + (eLpNorm f q (volume.restrict ((Ω : Set _) ∩
            ball (e.symm 0) ρ))).toReal) / lam + ‖u‖)).toNNReal β g
            (closure (Ω : Set _) ∩ ball (e.symm 0) ρ') ∧
          ∀ x ∈ closure (Ω : Set _) ∩ ball (e.symm 0) ρ', ‖g x‖ ≤
            C * ((KG + (eLpNorm f q (volume.restrict ((Ω : Set _) ∩
              ball (e.symm 0) ρ))).toReal) / lam + ‖u‖) := by
  obtain ⟨ρ, ρ', C, hρ, hρ', hC, H⟩ :=
    exists_holderOnWith_gradient_of_graph hβ hβ1 hβα hq hβq hh₀ hr₀ hγ0 hγ hγK hgraph 1 ratio M
  refine ⟨ρ, ρ', C, hρ, hρ', hC, fun {W u a G f Ka KG lam Lam} hW hell hratio hKa hKaM hKG hf hu0
    hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses_one (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨g, hg, hK, hM⟩ := H hW hell' hKa' hKaM' hKG' hf' hu0 hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

/-- *The $`C^{1,\beta}` estimate near a boundary point for zero boundary values, normalized by the
ellipticity constant.* Let {lean}`x` be a frontier point of a bounded open set {lean}`Ω`, near which
{lean}`Ω` is, in rigid coordinates centred at {lean}`x`, the region above the graph of a $`C^1`
function with {lean}`α`-Hölder derivative, and fix {lean}`ratio` and {lean}`M`. Then there is a ball
$`B(x, \rho)` and a constant $`\kappa`, depending only on the chart, {lean}`n`, {lean}`α`,
{lean}`β`, {lean}`q`, {lean}`ratio` and {lean}`M`, with the following property. Let the coefficients
$`a` be uniformly elliptic on $`\operatorname{closure}(\Omega)` with constants
$`\lambda \le \Lambda \le \operatorname{ratio} \cdot \lambda` and {lean}`α`-Hölder there with
constant $`K_a \le M \lambda`, and let $`G` be {lean}`α`-Hölder on $`\operatorname{closure}(\Omega)`
with constant $`K_G`. Then for every weak solution $`u \in H^1_0(\Omega)` of
$`-\partial_i(a^{ij} \partial_j u) = f - \operatorname{div} G` in {lean}`Ω` the gradient $`\nabla u`
agrees almost everywhere on $`\Omega \cap B(x, \rho)` with a function that is {lean}`β`-Hölder with
constant $`\kappa Q` and bounded by $`\kappa Q` on
$`B(x, \rho) \cap \operatorname{closure}(\Omega)`, where
$`Q = (K_G + \|f\|_{L^q(\Omega)}) / \lambda + \|u\|_{H^1(\Omega)}`.

Compare {name}`TauCeti.PDE.exists_holderOnWith_gradient_ball_inter_closure_of_graph`, whose constant
depends on $`\lambda`, $`\Lambda` and a bound for $`K_a` separately. -/
theorem exists_holderOnWith_gradient_ball_inter_closure_of_graph_of_le_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) {q : ℝ≥0∞} (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal) {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    {e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {γ : E → ℝ} {h₀ r₀ : ℝ} {Kγ : ℝ≥0} (hex : e x = 0) (hh₀ : 0 < h₀) (hr₀ : 0 < r₀)
    (hγ0 : γ 0 = 0) (hγ : ContDiff ℝ 1 γ) (hγK : HolderWith Kγ α (fderiv ℝ γ))
    (hgraph : ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ γ z.snd < z.fst)) (ratio M : ℝ) :
    ∃ ρ > 0, ∃ κ : ℝ≥0, ∀ {u : W1p0 volume Ω 2}
      {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
      {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
      {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Ka KG : ℝ≥0} {lam Lam : ℝ},
      UniformlyEllipticOn (closure (Ω : Set _)) a lam Lam → Lam ≤ ratio * lam →
      HolderOnWith Ka α (fun x => matrixBilinearForm (a x)) (closure (Ω : Set _)) →
      (Ka : ℝ) ≤ M * lam → HolderOnWith KG α G (closure (Ω : Set _)) →
      MemLp f q (volume.restrict (Ω : Set _)) →
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 (u : W1p volume Ω 2)
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
          ∫ x in Ω, f x * φ x) →
      ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        (W1p.gradient (u : W1p volume Ω 2) : EuclideanSpace ℝ (Fin (n + 1)) →
          EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict ((Ω : Set _) ∩ ball x ρ)] g ∧
        HolderOnWith (κ * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam +
          ‖u‖).toNNReal) β g (ball x ρ ∩ closure (Ω : Set _)) ∧
        ∀ y ∈ ball x ρ ∩ closure (Ω : Set _),
          ‖g y‖ ≤ κ * ((KG + (eLpNorm f q (volume.restrict (Ω : Set _))).toReal) / lam + ‖u‖) := by
  obtain ⟨ρ, hρ, κ, H⟩ := exists_holderOnWith_gradient_ball_inter_closure_of_graph hβ hβ1 hβα hq
    hβq hΩ hex hh₀ hr₀ hγ0 hγ hγK hgraph 1 ratio M
  refine ⟨ρ, hρ, κ, fun {u a G f Ka KG lam Lam} hell hratio hKa hKaM hKG hf hu => ?_⟩
  obtain ⟨hell', hKa', hKaM', -, hKG', hf', hu', hQ⟩ :=
    normalized_hypotheses_one (Γ := 0) hell hratio hKa hKaM (fun _ _ => by simp) hKG hf hu
  rw [smul_zero] at hu'
  obtain ⟨g, hg, hK, hM⟩ := H hell' hKa' hKaM' hKG' hf' hu'
  rw [hQ] at hK hM
  exact ⟨g, hg, hK, hM⟩

end PDE

end TauCeti
