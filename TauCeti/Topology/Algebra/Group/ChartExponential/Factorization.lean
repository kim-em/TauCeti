/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.ChartExponential
import TauCeti.Topology.Algebra.Group.Compact.AutomaticContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Homomorphisms into a compact group with one chart factor through the exponential

Let $`G` be a compact commutative topological group and $`V` a real normed space, with a chart
$`\varphi : G \to V`, $`\psi : V \to G` at $`0` as in {name}`TauCeti.tendsto_nsmul_chartExp`:
$`\varphi 0 = 0`, $`\psi \circ \varphi` is the identity near $`0`, $`\varphi` is continuous near
$`0`, $`\psi` is continuous at $`0`, and addition read in the chart satisfies
$`\|\varphi (\psi p + \psi q) - p - q\| \le C \|p\| \|q\|` near $`0`. Let $`e` =
{name (full := TauCeti.chartExp)}`chartExp` $`\psi`, an additive homomorphism from $`V` to $`G`, be
the exponential. This file shows that the additive homomorphisms $`\gamma` from a normed space $`W`
to $`G` such that $`\varphi \circ \gamma` is differentiable at $`0` are exactly the maps
$`e \circ F` with $`F : W \to V` continuous and linear, and that $`F` is the derivative of
$`\varphi \circ \gamma` at $`0`. No continuity of $`\gamma` is assumed. In particular $`e` is the
only additive homomorphism from $`V` to $`G` whose expression $`\varphi \circ e` in the chart has
derivative the identity at $`0`.

Derivatives and linear maps are over a normed field $`\mathbb{k}` over which $`V` and $`W` are
normed spaces. For the factorisation, $`\|n\| = n` in $`\mathbb{k}` for every natural number $`n`
(the class {name}`NormSMulClass` for $`\mathbb{Z}` acting on $`\mathbb{k}`), as in $`\mathbb{R}` and
$`\mathbb{C}`. With $`\mathbb{k} = \mathbb{C}`: a homomorphism whose expression in the chart is
complex differentiable at $`0` factors through $`e` by a complex linear map. No compatibility
between the $`\mathbb{k}`-structure of $`V` and its real structure is assumed.

For the factorisation, $`\gamma` is continuous at $`0` because $`\varphi \circ \gamma` is
({name}`AddMonoidHom.continuousAt_zero_of_continuousAt_comp`). Fix $`w` and put
$`u n = \varphi (\gamma (w / n))`. Then $`n \cdot u n \to F w` because $`F` is the derivative of
$`\varphi \circ \gamma` at $`0`, so $`n \cdot \psi(u(n)) \to e(F(w))` along
{lean}`Filter.hyperfilter ℕ`
({name (full := TauCeti.tendsto_nsmul_chartExp_of_tendsto)}`tendsto_nsmul_chartExp_of_tendsto`). For
large $`n` the point $`\gamma (w / n)` is close to $`0`, where $`\psi \circ \varphi` is the
identity, so $`n \cdot \psi(u(n)) = n \cdot \gamma(w / n) = \gamma(w)`. As $`G` is Hausdorff,
$`\gamma w` is $`e(F(w))`.

## Main results

For a chart $`(\varphi, \psi)` of a compact commutative topological group $`G` as above, and normed
spaces $`V` and $`W` over a normed field $`\mathbb{k}`:

* {forward (full := TauCeti.eq_chartExp_of_hasFDerivAt)}`eq_chartExp_of_hasFDerivAt`: if
  $`\|n\| = n` in $`\mathbb{k}` for every natural number $`n`, an additive homomorphism $`\gamma`
  from $`W` to $`G` such that $`\varphi \circ \gamma` has derivative $`F` at $`0` satisfies
  $`\gamma(w) = \operatorname{chartExp}(\psi, F(w))` for all $`w`.
* {forward (full := TauCeti.hasStrictFDerivAt_φ_chartExp_comp)}`hasStrictFDerivAt_φ_chartExp_comp`:
  conversely, for a continuous linear map $`F : W \to V`, the map
  $`w \mapsto \varphi(\operatorname{chartExp}(\psi, F(w)))` has strict derivative $`F` at $`0`.
* {forward (full := TauCeti.chartExp_comp_injective)}`chartExp_comp_injective`: a continuous linear
  map $`F : W \to V` is determined by the map $`w \mapsto \operatorname{chartExp}(\psi, F(w))`.

## References

* The factorisation of homomorphisms through the exponential is among the conclusions of the theorem
  New.exists_lie_exponential in the folder grh of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207. The statements here assume the bound on
  $`\varphi(\psi(p) + \psi(q)) - p - q` in place of analyticity of addition in the chart, no
  dimension hypothesis on $`V` or $`W`, and no continuity of the homomorphism.
* {name (scope := "TauCeti.Geometry.Lie.ContinuousFunctor")}`ContinuousMonoidHom.lieMap_apply_eq_of_lieExp`
  characterises a linear map $`\varphi` with $`\exp \circ \varphi = f \circ \exp` for a continuous
  homomorphism $`f` of Lie groups; it assumes Lie group structures, which the results here do not
  require.
-/

public section

open Filter Topology Asymptotics

variable {G V W 𝕜 : Type*} [AddCommGroup G] [TopologicalSpace G] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V]
  [NormedSpace 𝕜 W]

namespace TauCeti

section Chart

/- The hypotheses on the chart, as in `TauCeti.tendsto_nsmul_chartExp`: `G` is compact, `φ 0 = 0`,
`ψ ∘ φ = id` near `0`, `φ` is continuous near `0`, `ψ` is continuous at `0`, and addition in the
chart satisfies `‖φ (ψ p + ψ q) - p - q‖ ≤ C ‖p‖ ‖q‖` near `0`. -/
variable [IsTopologicalAddGroup G] [CompactSpace G] {φ : G → V} {ψ : V → G}
  (hφ0 : φ 0 = 0) (hψφ : ∀ᶠ x in 𝓝 (0 : G), ψ (φ x) = x)
  (hφ : ∀ᶠ x in 𝓝 (0 : G), ContinuousAt φ x) (hψ : ContinuousAt ψ 0)
  (hm : ∃ C : ℝ, ∀ᶠ x : V × V in 𝓝 0, ‖φ (ψ x.1 + ψ x.2) - x.1 - x.2‖ ≤ C * ‖x.1‖ * ‖x.2‖)
include hφ0 hψφ hφ hψ hm

/-- *Homomorphisms into a compact commutative group with one chart factor through the exponential.*
For a chart as in {name}`tendsto_nsmul_chartExp`, let {lean}`γ : W →+ G` be an additive homomorphism
such that $`\varphi \circ \gamma` has derivative {lean}`F` at $`0`, where {lean}`W` and {lean}`V`
are normed spaces over a normed field {lean}`𝕜` in which $`\|n\| = n` for every natural number $`n`,
such as $`\mathbb{R}` or $`\mathbb{C}`. Then {lean}`γ w = chartExp ψ (F w)` for every {lean}`w`.
Continuity of {lean}`γ` is not assumed: it follows from that of $`\varphi \circ \gamma` at $`0`
({name}`AddMonoidHom.continuousAt_zero_of_continuousAt_comp`). -/
theorem eq_chartExp_of_hasFDerivAt [NormSMulClass ℤ 𝕜] {γ : W →+ G} {F : W →L[𝕜] V}
    (hF : HasFDerivAt (fun w ↦ φ (γ w)) F 0) (w : W) : γ w = chartExp ψ (F w) := by
  have := IsTopologicalAddGroup.t2Space_of_continuousAt_of_eventually_eq hφ.self_of_nhds hψφ
  have hcast (n : ℕ) : ‖(n : 𝕜)‖ = n := norm_natCast n
  have : CharZero 𝕜 := charZero_of_inj_zero fun n h ↦ by simpa [h] using (hcast n).symm
  have hc : Tendsto (fun n : ℕ ↦ ‖(n : 𝕜)‖) atTop atTop := by
    simpa only [hcast] using tendsto_natCast_atTop_atTop (R := ℝ)
  -- `n • φ (γ (w / n)) → F w`, as `F` is the derivative of `φ ∘ γ` at `0` and `φ (γ 0) = 0`
  have hu : Tendsto (fun n : ℕ ↦ (n : ℝ) • φ (γ ((n : 𝕜)⁻¹ • w))) atTop (𝓝 (F w)) := by
    simpa [hφ0, Nat.cast_smul_eq_nsmul 𝕜, Nat.cast_smul_eq_nsmul ℝ] using hF.lim w hc
  -- `γ (w / n) → 0`, as `γ` is continuous at `0`
  have h0 : Tendsto (fun n : ℕ ↦ γ ((n : 𝕜)⁻¹ • w)) atTop (𝓝 0) := by
    have hb0 : Tendsto (fun n : ℕ ↦ (n : 𝕜)⁻¹ • w) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_smul] using (tendsto_inv_atTop_zero.comp hc).mul_const ‖w‖
    simpa only [map_zero, Function.comp_def] using
      (γ.continuousAt_zero_of_continuousAt_comp 𝕜 hψφ (hφ0 ▸ hψ) hF.continuousAt).tendsto.comp
        hb0
  -- so for large `n`, `n • ψ (φ (γ (w / n))) = n • γ (w / n) = γ w`
  have hev : (fun _ : ℕ ↦ γ w) =ᶠ[atTop] fun n : ℕ ↦ n • ψ (φ (γ ((n : 𝕜)⁻¹ • w))) := by
    filter_upwards [h0.eventually hψφ, eventually_ne_of_tendsto_norm_atTop hc 0] with n hn hn0
    rw [hn, ← map_nsmul, ← Nat.cast_smul_eq_nsmul 𝕜, smul_inv_smul₀ hn0]
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hev.filter_mono Nat.hyperfilter_le_atTop))
    (tendsto_nsmul_chartExp_of_tendsto hφ0 hψφ hφ hψ hm hu)

/-- For a chart as in {name}`tendsto_nsmul_chartExp` and a continuous linear map $`F : W \to V` of
normed spaces over a normed field {lean}`𝕜`, the map
$`w \mapsto \varphi(\operatorname{chartExp}(\psi, F(w)))` has strict derivative {lean}`F` at $`0`.
-/
theorem hasStrictFDerivAt_φ_chartExp_comp (F : W →L[𝕜] V) :
    HasStrictFDerivAt (fun w ↦ φ (chartExp ψ (F w))) F 0 := by
  -- `φ (e v) - φ (e v') - (v - v') = o(v - v')` at `(0, 0)`, which does not involve the scalars
  have h := hasStrictFDerivAt_iff_isLittleO.1 (hasStrictFDerivAt_φ_chartExp hφ0 hψφ hφ hψ hm)
  have hF : Tendsto (fun p : W × W ↦ (F p.1, F p.2)) (𝓝 (0, 0)) (𝓝 (0, 0)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hO : (fun p : W × W ↦ F p.1 - F p.2) =O[𝓝 (0, 0)] fun p ↦ p.1 - p.2 := by
    simpa only [map_sub] using F.isBigO_comp (fun p : W × W ↦ p.1 - p.2) (𝓝 (0, 0))
  rw [hasStrictFDerivAt_iff_isLittleO]
  simpa [Function.comp_def] using (h.comp_tendsto hF).trans_isBigO hO

/-- For a chart as in {name}`tendsto_nsmul_chartExp`, a continuous linear map $`F : W \to V` of
normed spaces over a normed field {lean}`𝕜` is determined by the map
$`w \mapsto \operatorname{chartExp}(\psi, F(w))`. -/
theorem chartExp_comp_injective :
    Function.Injective fun (F : W →L[𝕜] V) (w : W) ↦ chartExp ψ (F w) := fun F F' h ↦
  (hasStrictFDerivAt_φ_chartExp_comp hφ0 hψφ hφ hψ hm F).hasFDerivAt.unique <| by
    simpa only [congrFun h] using
      (hasStrictFDerivAt_φ_chartExp_comp hφ0 hψφ hφ hψ hm F').hasFDerivAt

end Chart

end TauCeti

end
