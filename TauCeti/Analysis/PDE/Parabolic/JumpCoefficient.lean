/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.InteriorRegularity
public import TauCeti.Analysis.PDE.Regularity.JumpCoefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# Interior $`H^2` regularity of parabolic equations fails for a coefficient with a jump

For a time-independent operator $`L u = -\partial_i(a^{ij} \partial_j u) + b^i \partial_i u + c u`
with $`a` uniformly elliptic, symmetric and *locally Lipschitz* on $`\Omega`, every weak solution of
the parabolic Dirichlet problem

$`\partial_t u + L u = F` in $`(t_0, t_1) \times \Omega`, $`u = 0` on
$`(t_0, t_1) \times \partial\Omega`, $`u(t_0) = u_0`,

with $`F \in L^2(t_0, t_1; L^2(\Omega))` and $`u_0 \in H^1_0(\Omega)`, lies in
$`L^2(t_0, t_1; H^2_{\mathrm{loc}}(\Omega))`
({name}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm`). This file shows that the
Lipschitz hypothesis cannot be dropped, even though the coefficient stays uniformly elliptic,
symmetric and measurable and the data keep their regularity.

The coefficient is the jump coefficient $`\kappa(x) I` = {name}`TauCeti.PDE.jumpCoefficient` $`n` on
$`\mathbb{R}^{n+1}`, with $`\kappa = 1` on $`\{x_0 > 0\}` and $`\kappa = 2` on its complement, and
$`b = 0`, $`c = 0`. It is uniformly elliptic
({name}`TauCeti.PDE.uniformlyEllipticOn_jumpCoefficient`) and symmetric
({name}`TauCeti.PDE.isSymm_jumpCoefficient`), but not locally Lipschitz on any open set meeting the
hyperplane $`\{x_0 = 0\}` ({name}`TauCeti.PDE.not_locallyLipschitzOn_jumpCoefficient`).

* On a bounded open $`\Omega` and for a compact $`K \subseteq \Omega`, some $`u_0 \in H^1_0(\Omega)`
  is a weak solution of $`-\operatorname{div}(\kappa \nabla u_0) = f` with $`f \in L^2(\Omega)` and
  equals the explicit solution {name}`TauCeti.PDE.jumpSolution`, $`x_0 / \kappa(x)`, on $`K` (in the
  TauCeti.PDE namespace,
  {name (full := TauCeti.PDE.exists_w1p0_forall_energyFormH1_jumpCoefficient_eq_inner_and_value_eq_jumpSolution)}`exists_w1p0_forall_energyFormH1_jumpCoefficient_eq_inner_and_value_eq_jumpSolution`,
  from {module}`TauCeti.Analysis.PDE.Regularity.JumpCoefficient`). One may take
  $`u_0 = \chi x_0 / \kappa` for a smooth cutoff $`\chi` equal to $`1` near $`K` and compactly
  supported in $`\Omega`: its flux is $`\kappa \nabla u_0 = \nabla(x_0 \chi)`, so
  $`f = -\Delta(x_0 \chi)`.
* The stationary curve $`u(t) = u_0`, with time derivative $`0` and the constant forcing
  $`F(t) = f`, is then a weak solution of the parabolic problem with initial value $`u_0`. If $`K`
  is the closure of an open $`V` meeting the hyperplane, $`u` does not lie in
  $`L^2(t_0, t_1; H^2(V))`, since the jump solution is not in $`W^{2,2}` of any open set meeting the
  hyperplane ({name}`TauCeti.PDE.not_exists_wkp_two_value_ae_eq_jumpSolution`). So the conclusion of
  the interior regularity theorem fails for this coefficient
  ({forward}`TauCeti.PDE.not_forall_exists_memLp_lowerOrder_eq_restrictL_jumpCoefficient`).

For $`n = 0` this is a statement on an interval around $`0`: a stationary solution of the heat
equation with the piecewise constant conductivity $`\kappa`, whose derivative jumps at $`0`, so that
it is not in $`H^2` there.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §7.1.3, Theorem 5 (improved regularity
  for smooth coefficients).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace

namespace TauCeti

namespace PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {n : ℕ}

/-- *Interior $`H^2` regularity in space fails for a parabolic equation with a jump coefficient.*
Let $`\Omega \subseteq \mathbb{R}^{n+1}` be bounded and open, let {lean}`V` be open with closure in
$`\Omega` and containing a point of the hyperplane $`\{x_0 = 0\}`, and let $`t_0 < t_1`. For the
jump coefficient $`\kappa I` = {lean}`TauCeti.PDE.jumpCoefficient n`, with $`b = 0` and $`c = 0`,
the conclusion of {name}`TauCeti.PDE.exists_memLp_lowerOrder_eq_restrictL_of_isSymm` fails on
{lean}`V`: not every weak solution of $`\partial_t u - \operatorname{div}(\kappa \nabla u) = F` in
$`(t_0, t_1) \times \Omega`, $`u = 0` on $`(t_0, t_1) \times \partial\Omega`, with
$`F \in L^2(t_0, t_1; L^2(\Omega))` and continuous $`L^2(\Omega)`-valued representative starting at
$`u_0 \in H^1_0(\Omega)`, lies in $`L^2(t_0, t_1; H^2(V))`.

The coefficient satisfies every other hypothesis of that theorem: it is uniformly elliptic
({name}`TauCeti.PDE.uniformlyEllipticOn_jumpCoefficient`) and symmetric
({name}`TauCeti.PDE.isSymm_jumpCoefficient`). It is not locally Lipschitz on $`\Omega`
({name}`TauCeti.PDE.not_locallyLipschitzOn_jumpCoefficient`). A counterexample is a stationary
solution $`u(t) = u_0` with $`u_0` equal to the explicit solution {name}`TauCeti.PDE.jumpSolution`
on {lean}`V`. -/
theorem not_forall_exists_memLp_lowerOrder_eq_restrictL_jumpCoefficient
    {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Omega)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hzV : z ∈ V) (hz : z 0 = 0) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) :
    ¬ ∀ (F : ℝ → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))))
        (u₀ : W1p0 volume Omega 2) (u : ℝ → W1p0 volume Omega 2)
        (u' : ℝ → StrongDual ℝ (W1p0 volume Omega 2))
        (w : ℝ → Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))),
        MemLp F 2 (volume.restrict (Ioo t₀ t₁)) →
        HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
          (fun t => (W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).gelfandDual
            (W1p0.valueL (u t))) u' 1 →
        MemLp u 2 (volume.restrict (Ioo t₀ t₁)) →
        MemLp u' 2 (volume.restrict (Ioo t₀ t₁)) →
        (∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 volume Omega 2,
          u' t v + energyFormH1 (jumpCoefficient n) 0 0 (u t : W1p volume Omega 2)
            (v : W1p volume Omega 2) = ⟪F t, W1p0.valueL v⟫_ℝ) →
        ContinuousOn w (Icc t₀ t₁) →
        (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w →
        w t₀ = W1p0.valueL u₀ →
        ∃ U : ℝ → Wkp volume V 2 2, MemLp U 2 (volume.restrict (Ioo t₀ t₁)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), Wkp.lowerOrder 1 (U t) =
            W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ))
              (u t : W1p volume Omega 2) := by
  intro H
  obtain ⟨u₀, f, hf, hval⟩ :=
    exists_w1p0_forall_energyFormH1_jumpCoefficient_eq_inner_and_value_eq_jumpSolution hb
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure (hb.subset hVΩ)) hVΩ
  -- The stationary curve `u(t) = u₀` solves the parabolic problem with forcing `F(t) = f`.
  obtain ⟨U, -, hU⟩ := H (fun _ => f) u₀ (fun _ => u₀) (fun _ => 0) (fun _ => W1p0.valueL u₀)
    (memLp_const f) (hasWeakLineDerivOn_const _) (memLp_const u₀)
    (memLp_const (0 : StrongDual ℝ (W1p0 volume Omega 2)))
    (.of_forall fun _ v => by simpa using hf v) continuousOn_const .rfl rfl
  -- At some time `t`, `U t ∈ W^{2,2}(V)` has first-order part `u₀`, which is the jump solution.
  have : (ae (volume.restrict (Ioo t₀ t₁))).NeBot := ae_restrict_neBot.2 (by simp [ht])
  obtain ⟨t, hUt⟩ := hU.exists
  refine not_exists_wkp_two_value_ae_eq_jumpSolution (p := 2) ENNReal.ofNat_ne_top hzV hz
    ⟨U t, ?_⟩
  have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  rw [Wkp.value_succ, hUt, Wkp.value_one (W1p.restrictL hVΩ' (u₀ : W1p volume Omega 2))]
  filter_upwards [W1p.value_restrictL_ae hVΩ' (u₀ : W1p volume Omega 2),
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVΩ) hval,
    ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 hx
  rw [h1, h2 (subset_closure hx)]

end PDE

end TauCeti
