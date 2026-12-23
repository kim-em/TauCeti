/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.Holder.Superposition
import TauCeti.Analysis.PDE.Quasilinear.GlobalHolder
import TauCeti.Analysis.PDE.Quasilinear.Regularity
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Bounded
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradient regularity up to the boundary for quasilinear divergence-form equations

Let $`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary: near
every frontier point, in rigid coordinates, $`\Omega` is the region above the graph of a $`C^1`
function with $`\alpha`-Hölder derivative. Consider the quasilinear Dirichlet problem

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div} G` in $`\Omega`, $`u = g` on
$`\partial\Omega`,

whose coefficient matrix depends on the solution, with the boundary values attained in the sense
that $`u - g \in H^1_0(\Omega)`. Suppose that $`A(\cdot, s)` is uniformly elliptic with constants
$`\lambda, \Lambda` on $`\operatorname{closure}(\Omega)` for every $`s`, and that on each bounded
range $`s \in [-M, M]` it is $`\alpha`-Hölder in $`x` and Lipschitz in $`s`, with constants
depending on $`M`; that $`G` is $`\alpha`-Hölder on $`\operatorname{closure}(\Omega)`, that
$`\nabla g` agrees almost everywhere with a field that is $`\alpha`-Hölder on
$`\operatorname{closure}(\Omega)`, and that $`f \in L^q(\Omega)`, $`q \ge 2`. This file proves that
the gradient of a weak solution is Hölder continuous up to the boundary.

* If the solution itself is $`\gamma`-Hölder on $`\Omega`, then $`\nabla u` agrees almost everywhere
  on $`\Omega` with a function that is $`\beta`-Hölder on $`\operatorname{closure}(\Omega)`, for
  every $`0 < \beta < 1` with $`\beta \le \alpha`, $`\beta \le \gamma` and
  $`\beta \le 1 - (n + 1) / q`
  ({forward}`TauCeti.PDE.exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith`).
* Every weak solution is Hölder continuous up to the boundary as soon as its boundary values are
  Lipschitz, at one exponent $`\alpha_0 \in (0, 1]` that depends only on $`\Omega`, $`\lambda`,
  $`\Lambda` and $`q`
  ({name}`Set.IsLipschitzDomain.exists_le_and_ae_eq_and_holderOnWith_quasilinear`, an instance of
  the estimate {name}`Set.IsLipschitzDomain.exists_ae_eq_and_holderOnWith_quasilinear`, which holds
  at every exponent below a De Giorgi bound and the Morrey gains). So $`\nabla u` agrees almost
  everywhere with a function that is $`\beta`-Hölder on $`\operatorname{closure}(\Omega)` for every
  such $`\beta` with $`\beta \le \alpha_0`
  ({forward}`TauCeti.PDE.exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear`). This applies
  in particular to the weak solutions constructed by Schauder's fixed-point theorem, in
  {name}`Set.IsLipschitzDomain`,
  {name (full := Set.IsLipschitzDomain.exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith)}`exists_sub_mem_w1p0Submodule_forall_energyFormH1_quasilinear_eq_and_holderOnWith`.
  Like that theorem, it is stated for
  $`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` tested against
  $`H^1_0(\Omega)`, that is for $`G = -F`.

This is the first step of the bootstrap from the Hölder continuity of weak solutions to their
regularity up to the boundary: the solution is Hölder, so the frozen coefficient is Hölder, so the
gradient is Hölder. Only the values of $`A` on the range of the solution enter, which is why the
Hölder and Lipschitz constants of $`A` are only needed on bounded ranges of $`s`; such coefficients
satisfy the measurability and continuity hypotheses of the existence theory
({name}`TauCeti.PDE.caratheodory_of_holderOnWith`).

## The argument

A weak solution $`u` solves the linear equation with the frozen coefficient $`a(x) = A(x, v(x))`,
where $`v` is the Hölder representative of $`u`, extended to $`\operatorname{closure}(\Omega)`.
Being Hölder on the bounded set $`\operatorname{closure}(\Omega)`, $`v` takes values in some
$`[-M, M]`. With $`\alpha' = \min \alpha \gamma` (and $`\alpha' \le 1`), the coefficient $`a` is
then $`\alpha'`-Hölder on $`\operatorname{closure}(\Omega)` with the constants of $`A` for that
range ({name}`HolderOnWith.superposition`), so the global Schauder estimate with boundary values
({name}`TauCeti.PDE.exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule`) applies at the
exponent $`\alpha'`. It needs a domain with $`C^{1,\alpha'}` boundary: the boundary graphs, $`C^1`
with $`\alpha`-Hölder derivative, agree near the chart centres with graphs whose derivative is
globally $`\alpha'`-Hölder ({name}`TauCeti.PDE.forall_frontier_chart_of_le`).

## References

* D. Gilbarg, N. S. Trudinger, _Elliptic Partial Differential Equations of Second Order_,
  Theorems 8.29 and 8.33, and the global regularity of quasilinear equations in Chapter 13.
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
  {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {lam Lam : ℝ} {KG Kg : ℝ≥0}
  {Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
  {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u g : W1p volume Ω 2} {q : ℝ≥0∞}

/-- *Gradient regularity up to the boundary for quasilinear equations with Hölder solutions.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary: for every
frontier point $`x` there are rigid coordinates $`e` with $`e(x) = 0` and a $`C^1` function $`\psi`
with $`\psi 0 = 0` and {lean}`α`-Hölder derivative such that, inside a normal cylinder, {lean}`Ω` is
the region above the graph of $`\psi`. Let $`A(x, s)` be uniformly elliptic with constants
$`\lambda, \Lambda` on $`\operatorname{closure}(\Omega)` for every $`s` and, for every $`M`,
{lean}`α`-Hölder in $`x \in \operatorname{closure}(\Omega)` uniformly in $`s \in [-M, M]` and
Lipschitz in $`s \in [-M, M]` uniformly in $`x \in \operatorname{closure}(\Omega)`. Let {lean}`G` be
{lean}`α`-Hölder on $`\operatorname{closure}(\Omega)`, let $`f \in L^q(\Omega)` with $`q \ge 2`, and
let $`u, g \in H^1(\Omega)` with $`u - g \in H^1_0(\Omega)` and $`\nabla g` almost everywhere equal
to a field {lean}`Dg` that is {lean}`α`-Hölder on $`\operatorname{closure}(\Omega)`. If {lean}`u` is
a weak solution of

$`-\partial_i(A^{ij}(x, u)\, \partial_j u) = f - \operatorname{div} G` in {lean}`Ω`,

that is
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} \langle G, \nabla\varphi\rangle + \int_{\Omega} f \varphi`
for every test function $`\varphi`, and {lean}`u` agrees almost everywhere on {lean}`Ω` with a
{lean}`γ`-Hölder function, then $`\nabla u` agrees almost everywhere on {lean}`Ω` with a function
that is {lean}`β`-Hölder on $`\operatorname{closure}(\Omega)`, for every $`0 < \beta < 1` with
$`\beta \le \alpha`, $`\beta \le \gamma` and $`\beta \le 1 - (n + 1) / q`, where
$`(n + 1) / \infty = 0`. -/
theorem exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith
    {α β γ : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) (hβα : β ≤ α) (hβγ : β ≤ γ) (hq : 2 ≤ q)
    (hβq : (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
        HolderWith Kψ α (fderiv ℝ ψ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (hA : ∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
      (fun x => A x s) lam Lam)
    (hAx : ∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
      HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
        (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hAs : ∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG : HolderOnWith KG α G (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hf : MemLp f q (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hug : u - g ∈ w1p0Submodule volume Ω 2)
    (hDg : ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg)
    (hDgK : HolderOnWith Kg α Dg (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    {v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {Kv : ℝ≥0}
    (hv : ⇑(W1p.value u) =ᵐ[volume.restrict Ω] v)
    (hvK : HolderOnWith Kv γ v Ω)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u
        (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x) :
    ∃ (h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (C : ℝ≥0),
      ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
      HolderOnWith C β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  set s := closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))
  -- The common exponent `α' = min α γ`, at most one.
  set α' : ℝ≥0 := min (min α γ) 1
  have hα'α : α' ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hα'γ : α' ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  have hβα' : β ≤ α' := le_min (le_min hβα hβγ) hβ1.le
  -- The Hölder representative of `u`, extended to `closure Ω`.
  obtain ⟨w, hwv, hwK⟩ := hvK.exists_eqOn_holderOnWith_closure (hβ.trans_le hβγ)
  obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ D :=
    ⟨_, fun x hx y hy => Metric.edist_le_diam_of_mem hΩ.closure hx hy⟩
  -- `w` is bounded on the bounded set `closure Ω`, so its values lie in some `[-M, M]`, where the
  -- constants of `A` are those for that range.
  obtain ⟨M, hM⟩ := (hwK.isBounded_image hΩ.closure).exists_norm_le
  obtain ⟨Kx, hKx⟩ := hAx M
  obtain ⟨L, hL⟩ := hAs M
  -- The coefficient frozen at `w` is `α'`-Hölder on `closure Ω`.
  have haK := (hwK.of_le hD hα'γ).superposition
    (fun x hx => abs_le.1 (hM _ (mem_image_of_mem _ hx)))
    (fun s hs => (hKx s hs).of_le hD hα'α) hL
  obtain ⟨C, -, H⟩ := exists_holderOnWith_gradient_closure_of_sub_mem_w1p0Submodule hβ hβ1 hβα'
    hq hβq hΩ (forall_frontier_chart_of_le hα'α (min_le_right _ _) hchart)
    lam Lam
    (Kx * D ^ ((α : ℝ) - α') + L * (Kv * D ^ ((γ : ℝ) - α')) : ℝ≥0)
  obtain ⟨Mg, hMg⟩ := (hDgK.isBounded_image hΩ.closure).exists_norm_le
  -- `u` solves the linear equation with the coefficient frozen at `w`.
  have hu' : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 (fun x => A x (w x)) 0 0 u
      (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      (∫ x in Ω, ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) x⟫_ℝ) +
        ∫ x in Ω, f x * φ x := fun φ => by
    rw [← hu φ]
    refine energyFormH1_congr_ae ?_ .rfl .rfl _ _
    filter_upwards [hv, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hxΩ
    rw [hx, hwv hxΩ]
  obtain ⟨h, hae, hK, -⟩ := H (Mg := Mg.toNNReal) (UniformlyEllipticOn.apply_of_forall hA w) haK
    le_rfl (hG.of_le hD hα'α) hf hug hDg (hDgK.of_le hD hα'α)
    (fun y hy => (hMg _ (mem_image_of_mem _ hy)).trans (Real.le_coe_toNNReal _)) hu'
  exact ⟨h, _, hae, hK⟩

/-- *Gradient regularity up to the boundary for quasilinear equations.* Let
$`\Omega \subseteq \mathbb{R}^{n+1}` be a bounded open set with $`C^{1,\alpha}` boundary: for every
frontier point $`x` there are rigid coordinates $`e` with $`e(x) = 0` and a $`C^1` function $`\psi`
with $`\psi 0 = 0` and {lean}`α`-Hölder derivative such that, inside a normal cylinder, {lean}`Ω` is
the region above the graph of $`\psi`. Let $`q \ge 2` and $`\lambda, \Lambda` be given. There is an
exponent $`\alpha_0 > 0`, depending on {lean}`Ω`, its boundary charts, {lean}`α`, {lean}`n`,
{lean}`q`, $`\lambda` and $`\Lambda`, with the following property.

Let $`A(x, s)` be uniformly elliptic with constants $`\lambda, \Lambda` on
$`\operatorname{closure}(\Omega)` for every $`s` and, for every $`M`, {lean}`α`-Hölder in
$`x \in \operatorname{closure}(\Omega)` uniformly in $`s \in [-M, M]` and Lipschitz in
$`s \in [-M, M]` uniformly in $`x \in \operatorname{closure}(\Omega)`. Let $`F` be {lean}`α`-Hölder
on $`\operatorname{closure}(\Omega)` and $`f \in L^q(\Omega)`. Let $`g \in H^1(\Omega)` have a value
$`G` that is bounded and Lipschitz on {lean}`Ω` and a gradient almost everywhere equal to a field
$`Dg` that is {lean}`α`-Hölder on $`\operatorname{closure}(\Omega)`. If $`u \in H^1(\Omega)` with
$`u - g \in H^1_0(\Omega)` is a weak solution of

$`-\operatorname{div}(A(x, u) \nabla u) = f + \operatorname{div}(F)` in {lean}`Ω`,

that is
$`\int_{\Omega} \langle A(x, u) \nabla u, \nabla\varphi\rangle = \int_{\Omega} f \varphi - \int_{\Omega} \langle F, \nabla\varphi\rangle`
for every $`\varphi \in H^1_0(\Omega)`, then $`\nabla u` agrees almost everywhere on {lean}`Ω` with
a function that is $`\beta`-Hölder on $`\operatorname{closure}(\Omega)`, for every $`0 < \beta < 1`
with $`\beta \le \alpha`, $`\beta \le \alpha_0` and $`\beta \le 1 - (n + 1) / q`, where
$`(n + 1) / \infty = 0`. -/
theorem exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear {α : ℝ≥0} (hq : 2 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hchart : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (ψ : E → ℝ) (h₀ r₀ : ℝ)
        (Kψ : ℝ≥0), e x = 0 ∧ 0 < h₀ ∧ 0 < r₀ ∧ ψ 0 = 0 ∧ ContDiff ℝ 1 ψ ∧
        HolderWith Kψ α (fderiv ℝ ψ) ∧
        ∀ z ∈ normalCylinder h₀ r₀, (e.symm z ∈ Ω ↔ ψ z.snd < z.fst))
    (lam Lam : ℝ) :
    ∃ α₀ : ℝ≥0, 0 < α₀ ∧ ∀ {β : ℝ≥0}, 0 < β → β < 1 → β ≤ α → β ≤ α₀ →
      (β : ℝ) ≤ 1 - ((n : ℝ) + 1) / q.toReal →
      ∀ {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
        {F Dg : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
        {f G : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {u g : W1p volume Ω 2}
        {KF Kg K₀ K₁ : ℝ≥0},
        (∀ s, UniformlyEllipticOn (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
          (fun x => A x s) lam Lam) →
        (∀ M : ℝ, ∃ Kx : ℝ≥0, ∀ s ∈ Icc (-M) M,
          HolderOnWith Kx α (fun x => matrixBilinearForm (A x s))
            (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))) →
        (∀ M : ℝ, ∃ L : ℝ≥0, ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))),
          LipschitzOnWith L (fun s => matrixBilinearForm (A x s)) (Icc (-M) M)) →
        HolderOnWith KF α F (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        MemLp f q (volume.restrict Ω) →
        u - g ∈ w1p0Submodule volume Ω 2 →
        ⇑(W1p.gradient g) =ᵐ[volume.restrict Ω] Dg →
        HolderOnWith Kg α Dg (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        ⇑(W1p.value g) =ᵐ[volume.restrict Ω] G →
        LipschitzOnWith K₁ G Ω → (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), |G x| ≤ K₀) →
        (∀ φ : W1p0 volume Ω 2,
          energyFormH1 (fun x => A x (W1p.value u x)) 0 0 u (φ : W1p volume Ω 2) =
            ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω 2) x ∂volume -
              ∫ x in Ω, ⟪F x, W1p.gradient (φ : W1p volume Ω 2) x⟫_ℝ ∂volume) →
        ∃ (h : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))) (C : ℝ≥0),
          ⇑(W1p.gradient u) =ᵐ[volume.restrict Ω] h ∧
          HolderOnWith C β h (closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  by_cases hqn : (n : ℝ≥0∞) + 1 < q
  swap
  · exact ⟨1, one_pos, fun hβ _ _ _ hβq =>
      absurd (natCast_add_one_lt_of_le_one_sub_div (NNReal.coe_pos.2 hβ)
        (zero_lt_two.trans_le hq).ne' hβq) hqn⟩
  have hΩL : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E :=
    isLipschitzDomain_of_contDiffAt fun x hx => by
      obtain ⟨e, ψ, h₀, r₀, -, hex, hh₀, hr₀, hψ0, hψ, -, hgraph⟩ := hchart x hx
      exact ⟨e, ψ, h₀, r₀, hex, hh₀, hr₀, hψ0, hψ.contDiffAt, hgraph⟩
  -- The global Hölder estimate, with `f ∈ Lʳ` for some `r ≤ q` and the bounded field `F` in
  -- `L^{n + 3}`.
  obtain ⟨r, α₀, C₀, hrq, hα₀, -, -, hreg⟩ :=
    hΩL.exists_le_and_ae_eq_and_holderOnWith_quasilinear (mu := volume) hΩ lam Lam
      (by simpa using hqn)
  refine ⟨α₀, hα₀, fun {β} hβ hβ1 hβα hβα₀ hβq {A F Dg f G u g KF Kg K₀ K₁} hA hAx hAs hF hf
    hug hDg hDgK hgG hGL hG0 hu => ?_⟩
  have hα : 0 < α := hβ.trans_le hβα
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  -- The bounded field `F` lies in every `Lᵖ(Ω)`.
  obtain ⟨MF, hMF⟩ := (hF.isBounded_image hΩ.closure).exists_norm_le
  have hFtop : MemLp F ⊤ (volume.restrict Ω) :=
    memLp_top_of_bound (((hF.continuousOn hα).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet) MF (ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx =>
        hMF _ (mem_image_of_mem _ (subset_closure hx)))
  -- The global Hölder estimate: `u` agrees with an `α₀`-Hölder function.
  obtain ⟨hAΩ, hAm, hAc⟩ := caratheodory_of_holderOnWith hα hA hAx hAs
  obtain ⟨v, hv, hvK⟩ := hreg hAΩ hAm hAc
    (hf.mono_exponent hrq) (hFtop.mono_exponent le_top) hug hu hgG hGL hG0
  exact exists_gradient_ae_eq_and_holderOnWith_closure_quasilinear_of_holderOnWith hβ hβ1 hβα
    hβα₀ hq hβq hΩ hchart hA hAx hAs hF.neg hf hug hDg hDgK hv hvK
    (energyFormH1_ofTestFunctionₗ_eq_of_forall_w1p0 hu)

end PDE

end TauCeti
