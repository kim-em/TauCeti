/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Sobolev
public import TauCeti.Analysis.Sobolev.AubinLions.WholeSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The Aubin–Lions theorem for solenoidal fields

Let $`\mu` be an additive Haar measure on a finite-dimensional real inner product space $`E`. Weak
solutions of the Navier–Stokes equations and their approximations take values in $`H^1_{\sigma}(E)`,
and their time derivatives are estimated in the dual $`(H^1_{\sigma}(E))^*` of the Gelfand triple
$`H^1_{\sigma}(E) \hookrightarrow L^2_{\sigma}(E) \hookrightarrow (H^1_{\sigma}(E))^*`, because the
equations are tested against solenoidal fields only. The local Aubin–Lions theorem on the whole
space
({name}`TauCeti.exists_subseq_forall_isBounded_tendsto_eLpNorm_restrictOfSubsetL_of_hasWeakLineDerivOn`)
asks instead for time derivatives in $`H^{-1}(E; E)`, the dual of the full space $`H^1(E; E)`.

The Leray projection $`\mathbb{P} : H^1(E; E) \to H^1_{\sigma}(E)` bridges the two duals. For
$`v \in H^1_{\sigma}(E)` and $`w \in H^1(E; E)`,
$`\int \langle v, w \rangle = \int \langle v, \mathbb{P} w \rangle`
({name}`TauCeti.SolenoidalW1p.gelfandDual_prev_subtypeₗᵢ`), so a path in $`H^1_{\sigma}(E)` whose
pairing with $`H^1_{\sigma}(E)` has the weak time derivative $`u'` has, as a path in $`H^1(E; E)`,
the weak time derivative $`u' \circ \mathbb{P}` in $`H^{-1}(E; E)`
({forward}`TauCeti.SolenoidalW1p.hasWeakLineDerivOn_gelfandDual_prev_subtypeₗᵢ`). Its size is
controlled by the norm of $`\mathbb{P}` on $`H^1`.

This gives the compactness step of Leray's construction of weak solutions: a sequence bounded in
$`L^p(a, b; H^1_{\sigma}(E))` whose time derivatives are bounded in
$`L^r(a, b; (H^1_{\sigma}(E))^*)`, $`r > 1`, has a subsequence converging in $`L^p(a, b; L^2(B; E))`
for every bounded set $`B \subseteq E`
({forward}`TauCeti.SolenoidalW1p.exists_subseq_forall_isBounded_tendsto_eLpNorm_of_hasWeakLineDerivOn`).

## References

* J. Leray, _Sur le mouvement d'un liquide visqueux emplissant l'espace_, Acta Math. 63 (1934),
  193–248.
* R. Temam, _Navier–Stokes Equations: Theory and Numerical Analysis_, AMS Chelsea, 2001,
  Chapter III, §1 and §3.
* J. Simon, _Compact sets in the space $`L^p(0, T; B)`_, Ann. Mat. Pura Appl. *146* (1987),
  65–96.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

/-- *Time derivatives in $`(H^1_{\sigma})^*` are time derivatives in $`H^{-1}`.* If the pairing of a
path {lean}`u` in $`H^1_{\sigma}(E)` with $`H^1_{\sigma}(E)` has the weak derivative {lean}`u'` in
$`(H^1_{\sigma}(E))^*`, then its pairing with the full space $`H^1(E; E)`,
$`w \mapsto \int \langle u, w \rangle`, has the weak derivative $`w \mapsto u'(\mathbb{P} w)`. -/
theorem hasWeakLineDerivOn_gelfandDual_prev_subtypeₗᵢ {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} {Ω : Opens X}
    {s : X} {u : X → SolenoidalW1p E 2 μ} {u' : X → StrongDual ℝ (SolenoidalW1p E 2 μ)}
    (h : HasWeakLineDerivOn ν Ω (fun t ↦ (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (u t))) u' s) :
    HasWeakLineDerivOn ν Ω (fun t ↦ (WeakDerivStep.prevL
        (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
          (WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ (u t))))
      (fun t ↦ (u' t).comp (lerayProjectionL μ)) s := by
  -- Apply precomposition with `ℙ`, the transpose `(H¹_σ(E))* → H⁻¹(E; E)` of `ℙ`. It is built
  -- here, and again in `eLpNorm_comp_lerayProjectionL_le`, rather than declared once: a declared
  -- map `(H¹_σ(E))* →L[ℝ] H⁻¹(E; E)` carries the topology of `→L[ℝ]` on the two duals, which does
  -- not unify with the normed structure used by weak derivatives, since `SolenoidalW1p` is not
  -- exposed.
  have h' := h.clm_comp (LinearMap.mkContinuous
    { toFun := fun ℓ ↦ ℓ.comp (lerayProjectionL μ)
      map_add' := fun ℓ ℓ' ↦ add_comp ℓ ℓ' (lerayProjectionL μ)
      map_smul' := fun c ℓ ↦ smul_comp c ℓ (lerayProjectionL μ) }
    ‖lerayProjectionL μ‖ fun ℓ ↦ (opNorm_comp_le ℓ (lerayProjectionL μ)).trans_eq (mul_comm _ _))
  simp only [LinearMap.mkContinuous_apply] at h'
  simp only [gelfandDual_prev_subtypeₗᵢ]
  -- The linear map applied to `ℓ` is `ℓ.comp ℙ` by its `toFun` field.
  exact h'

/-- Precomposition with $`\mathbb{P}` maps $`L^r(\nu; (H^1_{\sigma}(E))^*)` to
$`L^r(\nu; H^{-1}(E; E))`, with norm at most the norm of $`\mathbb{P}` on $`H^1(E; E)`. -/
private theorem eLpNorm_comp_lerayProjectionL_le {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {r : ℝ≥0∞} (u' : X → StrongDual ℝ (SolenoidalW1p E 2 μ)) :
    eLpNorm (fun t ↦ (u' t).comp (lerayProjectionL μ)) r ν ≤
      ‖lerayProjectionL μ‖ₑ * eLpNorm u' r ν := by
  refine (ContinuousLinearMap.eLpNorm_comp_le (u := u') (μ := ν) (p := r)
    (σ₁₂ := RingHom.id ℝ) (LinearMap.mkContinuous
      { toFun := fun ℓ ↦ ℓ.comp (lerayProjectionL μ)
        map_add' := fun ℓ ℓ' ↦ add_comp ℓ ℓ' (lerayProjectionL μ)
        map_smul' := fun c ℓ ↦ smul_comp c ℓ (lerayProjectionL μ) }
      ‖lerayProjectionL μ‖ fun ℓ ↦ (opNorm_comp_le ℓ (lerayProjectionL μ)).trans_eq
        (mul_comm _ _))).trans ?_
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)

/-- The restriction to {lean}`B` of the field of $`v \in H^1_{\sigma}(E)`, computed in $`H^1(E; E)`
over {lean}`μ.restrict ⊤` as in the Aubin–Lions theorem on the whole space, is the restriction to
{lean}`B` of its class in $`L^2(\mu; E)`. -/
private theorem restrictOfSubsetL_prev_subtypeₗᵢ (B : Set E) (v : SolenoidalW1p E 2 μ) :
    Lp.restrictOfSubsetL (t := ((⊤ : Opens E) : Set E)) (subset_univ B)
        (WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ v)) =
      LpToLpRestrictCLM E E ℝ μ 2 B (toLpL E 2 μ v : Lp E 2 μ) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_restrictOfSubsetL (subset_univ B)
      (WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ v)),
    LpToLpRestrictCLM_coeFn ℝ B (toLpL E 2 μ v : Lp E 2 μ)] with x h₁ h₂
  rw [h₁, h₂, coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]

/-- *The Aubin–Lions theorem for solenoidal fields.* Let $`1 \le p \le \infty` and
$`1 < r \le \infty`. Let $`u(n)` be bounded in $`L^p(a, b; H^1_{\sigma}(E))`, and let the
$`(H^1_{\sigma}(E))^*`-valued functions $`t \mapsto (v \mapsto \int \langle u(n, t), v \rangle)`
have weak time derivatives $`u'(n)` on $`(a, b)` bounded in $`L^r(a, b; (H^1_{\sigma}(E))^*)`. Then
for one subsequence of $`u(n)`, the restrictions of the fields to $`B` converge in
$`L^p(a, b; L^2(B; E))` for every bounded set $`B \subseteq E`. -/
theorem exists_subseq_forall_isBounded_tendsto_eLpNorm_of_hasWeakLineDerivOn {p r : ℝ≥0∞}
    {a b : ℝ} {M M' : ℝ≥0} {u : ℕ → ℝ → SolenoidalW1p E 2 μ}
    {u' : ℕ → ℝ → StrongDual ℝ (SolenoidalW1p E 2 μ)} (hp : 1 ≤ p) (hr : 1 < r)
    (huM : ∀ n, eLpNorm (u n) p (volume.restrict (Ioo a b)) ≤ M)
    (hderiv : ∀ n, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ (toLpL E 2 μ).gelfandDual (toLpL E 2 μ (u n t))) (u' n) 1)
    (hu'M : ∀ n, eLpNorm (u' n) r (volume.restrict (Ioo a b)) ≤ M') :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ B : Set E, Bornology.IsBounded B →
      ∃ g : ℝ → Lp E 2 (μ.restrict B), MemLp g p (volume.restrict (Ioo a b)) ∧
        Tendsto (fun n ↦ eLpNorm (fun t ↦
            LpToLpRestrictCLM E E ℝ μ 2 B (toLpL E 2 μ (u (φ n) t) : Lp E 2 μ) - g t) p
          (volume.restrict (Ioo a b))) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, h⟩ :=
    exists_subseq_forall_isBounded_tendsto_eLpNorm_restrictOfSubsetL_of_hasWeakLineDerivOn
      (M' := ‖lerayProjectionL μ‖₊ * M') hp hr
      (fun n ↦ by simpa only [LinearIsometry.eLpNorm_comp] using huM n)
      (fun n ↦ hasWeakLineDerivOn_gelfandDual_prev_subtypeₗᵢ (hderiv n))
      fun n ↦ (eLpNorm_comp_lerayProjectionL_le (u' n)).trans <| by
        rw [ENNReal.coe_mul, eNorm_eq_nnNorm]
        gcongr
        exact hu'M n
  exact ⟨φ, hφ, fun B hB ↦ by simpa only [restrictOfSubsetL_prev_subtypeₗᵢ] using h B hB⟩

end SolenoidalW1p

end TauCeti
