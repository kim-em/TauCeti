/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pairing
public import TauCeti.Geometry.Manifold.DeRham.Integration.FiberFlux
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairings of the cutoff current with closed forms

Let $`(V, J, \nabla)` be a Hermitian line over an oriented manifold $`M` without boundary, with real
curvature form $`f` ({name}`CovariantDerivative.lineCurvatureForm`), so that $`i F_\nabla = -f`, and
let

$`\Theta = i F_\nabla + d(\chi(|\alpha|^2) \tau) = d(\chi(|\alpha|^2) \tau) - f`

be the cutoff current of a smooth section $`\alpha` ({name}`CovariantDerivative.cutoffCurrent`).
This file shows that the pairing $`\int_M \Theta \land \zeta` with a compactly supported closed form
$`\zeta` is determined by the line: it equals $`-\int_M f' \land \zeta` for the curvature form $`f'`
of any unitary connection $`\nabla'` on $`(V, J)`, and so does not depend on the section $`\alpha`,
the cutoff $`\chi` or the connection $`\nabla`.

* *Connection independence.* Two unitary connections differ by $`\theta \otimes J` for a smooth
  one-form $`\theta` ({name}`CovariantDerivative.lineDifferenceForm`), and their curvature forms
  differ by the exact form $`d\theta`
  ({name}`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). The wedge of an
  exact form with a compactly supported closed form integrates to zero on a manifold without
  boundary ({name}`TauCeti.integralTopForm_wedge_eq_zero_of_mem_exactForms`), so
  $`\int_M f' \land \zeta = \int_M f \land \zeta`
  ({name}`CovariantDerivative.IsHermitianLine.integralTopForm_lineCurvatureForm_wedge_eq`, in
  {module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.Pairing`).
* *The cutoff current.* $`\Theta + f = d(\chi(|\alpha|^2) \tau)` is exact, so
  $`\int_M \Theta \land \zeta = -\int_M f \land \zeta`
  ({forward}`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`), and
  the pairing is the same for any two sections, cutoffs and unitary connections
  ({forward}`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a closed symplectic
four-manifold $`(X, \omega)` to pseudoholomorphic curves, $`V` is the twisting line $`E`, the
connection and the section $`\alpha` vary with the parameter $`r` and the solution, and
$`\zeta = \omega`. The pairing $`\int_X \Theta \land \omega`, the area of the cutoff current, is
then the same for every $`r` and every solution: it is $`-\int_X f_0 \land \omega` for any fixed
unitary connection with curvature form $`f_0`, which by the Chern–Weil formula, not used here, is
$`2\pi \langle c_1(E) \cup [\omega], [X]\rangle`. This is what turns the bound of the mass of the
cutoff current by its area plus a small cone defect into an $`r`-independent mass bound.

*On a tube.* Near a pseudoholomorphic curve $`S` the same pairing is read on $`S \times \mathbb{C}`,
through a smooth map $`\Phi : S \times \mathbb{C} \to M` such as a tubular chart followed by a
normal dilation; the current there is $`\Phi^*\Theta`. If $`\chi = 1` above $`c` and the preimage
$`\Phi^{-1}\{|\alpha|^2 \le c\}` is compact, then $`\Phi^*\Theta` is a compactly supported closed
two-form, since $`\Theta` is closed and supported in $`\{|\alpha|^2 \le c\}`
({forward}`CovariantDerivative.IsHermitianLine.mpullback_cutoffCurrent_mem_compactlySupportedClosedForms`,
a case of {name}`TauCeti.SmoothForm.mpullback_mem_compactlySupportedClosedForms`). Its flux through
$`\{x\} \times \mathbb{C}`, the integral of $`\Theta` over the normal disc $`w \mapsto \Phi (x, w)`,
does not depend on $`x`
({forward}`CovariantDerivative.IsHermitianLine.integral_mpullback_cutoffCurrent_eq`, a case of
{name}`TauCeti.SmoothForm.IsClosed.integral_mpullback_eq`), and for the taming form
$`\Omega = K \pi^*\beta + d\eta` of a compactly supported two-form $`\beta` on an oriented surface
$`S`, $`\int_{S \times \mathbb{C}} \Phi^*\Theta \land \Omega = K m \int_S \beta` with $`m` that flux
({forward (full := CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ)}`IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`,
a case of
{name}`TauCeti.SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`).
With $`\int_S \beta = \operatorname{area}(S)` this is the identity
$`T(\Omega) = K m \operatorname{area}(S)` through which, together with the cone defect, the taming
form controls the mass of the dilated current.

## Main results

* {forward}`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq_neg`:
  $`\int_M \Theta \land \zeta = -\int_M f' \land \zeta` for the curvature form $`f'` of any unitary
  connection.
* {forward}`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_eq`: the pairing
  of the cutoff current does not depend on the section, the cutoff or the unitary connection.
* {forward}`CovariantDerivative.IsHermitianLine.mpullback_cutoffCurrent_mem_compactlySupportedClosedForms`:
  the cutoff current pulled back along a map $`\Phi` with compact preimage
  $`\Phi^{-1}\{|\alpha|^2 \le c\}` is compactly supported and closed.
* {forward}`CovariantDerivative.IsHermitianLine.integral_mpullback_cutoffCurrent_eq`: the flux of
  the cutoff current through the normal discs of a tube is constant.
* {forward (full := CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ)}`IsHermitianLine.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`
  (in the namespace {name}`CovariantDerivative`): the taming pairing
  $`\int_{S \times \mathbb{C}} \Phi^*\Theta \land (K \pi^*\beta + d\eta) = K m \int_S \beta`.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

noncomputable section

open Bundle Filter TauCeti
open scoped ContDiff Manifold Topology

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [ContMDiffCovariantDerivative cov' ∞] {J : Π x : M, V x →L[ℝ] V x} {l : ℕ}

/-- *The pairing of the cutoff current with a compactly supported closed form.* On an oriented
manifold without boundary, the cutoff current $`\Theta = d(\chi(|\alpha|^2) \tau) - f` of a smooth
section {lean}`α` of a Hermitian line, for a smooth cutoff {lean}`χ` vanishing near $`0`, satisfies
$`\int_M \Theta \land \zeta = -\int_M f' \land \zeta` for every compactly supported closed form
{lean}`ζ`, where $`f'` is the curvature form of any unitary connection on the line, in particular of
the connection defining $`\Theta`. -/
theorem integralTopForm_cutoffCurrent_wedge_eq_neg (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) =
      -integralTopForm o ((cov'.lineCurvatureForm J).wedge ζ.val) := by
  rw [hL.integralTopForm_lineCurvatureForm_wedge_eq hL' o hζ]
  let Θ : SmoothForm I M ℝ 2 :=
    ⟨_, (hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).mem_smoothBundleForms⟩
  let f : SmoothForm I M ℝ 2 := ⟨_, hL.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  -- `Θ - (0 - f) = Θ + f = d(χ(|α|²) τ)` is exact.
  have hexact : Θ - (0 - f) ∈ exactForms I M 2 := by
    rw [zero_sub, sub_neg_eq_add]
    exact hL.cutoffCurrent_add_lineCurvatureForm_mem_exactForms hα hχ hχ₀ rfl rfl
  rw [integralTopForm_wedge_eq_of_sub_mem_exactForms o hexact hζ,
    integralTopForm_wedge_sub_left o 0 f ((mem_compactlySupportedClosedForms I).1 hζ).1]
  simp [f]

/-- *The pairing of the cutoff current is topological*: on an oriented manifold without
boundary, the cutoff currents of two smooth sections of a Hermitian line, for two unitary
connections and two smooth cutoffs vanishing near $`0`, have the same pairing with every compactly
supported closed form. -/
theorem integralTopForm_cutoffCurrent_wedge_eq (hL : cov.IsHermitianLine J)
    (hL' : cov'.IsHermitianLine J) {α α' : Π x : M, V x} (hα : CMDiff ∞ (T% α))
    (hα' : CMDiff ∞ (T% α')) {χ χ' : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0)
    (hχ' : ContDiff ℝ ∞ χ') (hχ₀' : χ' =ᶠ[𝓝 0] 0) (o : Manifold.Orientation I M (Fin (2 + l)))
    {ζ : SmoothForm I M ℝ l} (hζ : ζ ∈ compactlySupportedClosedForms I M l) :
    integralTopForm o ((cov'.cutoffCurrent J χ' α').wedge ζ.val) =
      integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) := by
  rw [hL'.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα' hχ' hχ₀' o hζ,
    hL.integralTopForm_cutoffCurrent_wedge_eq_neg hL hα hχ hχ₀ o hζ]

end CovariantDerivative.IsHermitianLine

/-! ### The cutoff current on a tube -/

namespace CovariantDerivative.IsHermitianLine

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}
  {α : Π x : M, V x} {χ : ℝ → ℝ} {c : ℝ} {Θ : SmoothForm I M ℝ 2}

/-- *The pulled-back cutoff current is compactly supported and closed.* Let {lean}`Θ` be the cutoff
current of a smooth section {lean}`α` of a Hermitian line over {lean}`M`, for a smooth cutoff
{lean}`χ` vanishing near $`0` and equal to $`1` above {lean}`c`. If $`\Phi : N \to M` is a smooth
map such that the preimage $`\Phi^{-1}\{|\alpha|^2 \le c\}` is compact, then $`\Phi^*\Theta` is a
compactly supported closed two-form on {lean}`N`. This is
{name}`TauCeti.SmoothForm.mpullback_mem_compactlySupportedClosedForms`, since {lean}`Θ` is closed
and supported in $`\{|\alpha|^2 \le c\}`. -/
theorem mpullback_cutoffCurrent_mem_compactlySupportedClosedForms
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    (hΘ : Θ.val = cov.cutoffCurrent J χ α) {Φ : N → M} (hΦ : ContMDiff IN I ∞ Φ)
    (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c})) :
    SmoothForm.mpullback Φ hΦ Θ ∈ compactlySupportedClosedForms IN N 2 := by
  refine SmoothForm.mpullback_mem_compactlySupportedClosedForms ?_ hΦ
    (hΘ ▸ hL.isCompact_preimage_tsupport_cutoffCurrent hα hχ₀ hχ₁ hΦ.continuous hK)
  rw [SmoothForm.isClosed_def, hΘ]
  exact hL.mextDeriv_cutoffCurrent hα hχ hχ₀

/-- *The flux of the cutoff current through the normal discs of a tube is constant.* Let $`\Theta`
be the cutoff current of a smooth section {lean}`α` of a Hermitian line over {lean}`M`, for a smooth
cutoff {lean}`χ` vanishing near $`0` and equal to $`1` above {lean}`c`, and let
$`\Phi : S \times \mathbb{C} \to M` be a smooth map from a preconnected manifold {lean}`S` without
boundary times $`\mathbb{C}`, such that the preimage $`\Phi^{-1}\{|\alpha|^2 \le c\}` lies over a
compact set {lean}`K` of the fibre. Then the integral of $`\Theta` over the normal disc
$`w \mapsto \Phi (x, w)` does not depend on {lean}`x`. This is
{name}`TauCeti.SmoothForm.IsClosed.integral_mpullback_eq`, since $`\Theta` is closed and supported
in $`\{|\alpha|^2 \le c\}`. -/
theorem integral_mpullback_cutoffCurrent_eq
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
    {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
    [IS.Boundaryless] [PreconnectedSpace S]
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    {Φ : S × ℂ → M} (hΦ : ContMDiff (IS.prod 𝓘(ℝ, ℂ)) I ∞ Φ) {K : Set ℂ} (hK : IsCompact K)
    (hΦK : Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c} ⊆ Set.univ ×ˢ K) (x y : S) :
    ∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (x, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I] =
      ∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (y, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I] := by
  let Θ : SmoothForm I M ℝ 2 :=
    ⟨_, (hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).mem_smoothBundleForms⟩
  exact SmoothForm.IsClosed.integral_mpullback_eq (θ := Θ)
    ((SmoothForm.isClosed_def _).2 (hL.mextDeriv_cutoffCurrent hα hχ hχ₀)) hΦ hK
    ((Set.preimage_mono (hL.tsupport_cutoffCurrent_subset_of_eventuallyEq_zero hα hχ₀ hχ₁)).trans
      hΦK) x y

/-- *The taming pairing of the cutoff current on a tube.* Let {lean}`Θ` be the cutoff current of a
smooth section {lean}`α` of a Hermitian line over {lean}`M`, for a smooth cutoff {lean}`χ` vanishing
near $`0` and equal to $`1` above {lean}`c`, and let $`\Phi : S \times \mathbb{C} \to M` be a smooth
map from the product of a σ-compact preconnected oriented surface {lean}`S` with $`\mathbb{C}`, such
that the preimage $`\Phi^{-1}\{|\alpha|^2 \le c\}` is compact. For a compactly supported two-form
{lean}`β` on {lean}`S`, a one-form {lean}`η` on $`S \times \mathbb{C}` and a constant {lean}`K`, the
form $`\Omega = K \pi^*\beta + d\eta` pairs with $`\Phi^*\Theta` to

$`\int_{S \times \mathbb{C}} \Phi^*\Theta \land (K \pi^*\beta + d\eta) = K m \int_S \beta`,

where $`m` is the integral of {lean}`Θ` over the normal disc $`w \mapsto \Phi (x_0, w)` through any
point {lean}`x₀`, for the product of the orientation of {lean}`S` and the standard orientation of
$`\mathbb{C}`. This is
{name}`TauCeti.SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ`,
since {lean}`Θ` is closed and supported in $`\{|\alpha|^2 \le c\}`. -/
theorem integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ
    {ES HS S : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [FiniteDimensional ℝ ES]
    [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IS ∞ S] [IS.Boundaryless] [T2Space S] [SigmaCompactSpace S] [PreconnectedSpace S]
    (o : Manifold.Orientation IS S (Fin 2))
    (hL : cov.IsHermitianLine J) (hα : CMDiff ∞ (T% α)) (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ₁ : Set.EqOn χ 1 (Set.Ioi c))
    (hΘ : Θ.val = cov.cutoffCurrent J χ α) {Φ : S × ℂ → M}
    (hΦ : ContMDiff (IS.prod 𝓘(ℝ, ℂ)) I ∞ Φ) (hK : IsCompact (Φ ⁻¹' {x | ‖α x‖ ^ 2 ≤ c}))
    (x₀ : S) (K : ℝ) {β : SmoothForm IS S ℝ 2} (hβ : β ∈ compactlySupportedForms IS S 2)
    (η : SmoothForm (IS.prod 𝓘(ℝ, ℂ)) (S × ℂ) ℝ 1) :
    integralTopForm (o.prod (Manifold.Orientation.model (I := 𝓘(ℝ, ℂ)) Complex.orientation
        (by simp [Complex.finrank_real_complex])))
      (SmoothForm.wedge (SmoothForm.mpullback Φ hΦ Θ)
        (K • SmoothForm.mpullback Prod.fst contMDiff_fst β +
          mextDerivₗ (IS.prod 𝓘(ℝ, ℂ)) (F := ℝ) 1 η)).val =
      K * (∫ w : ℂ, mpullback 𝓘(ℝ, ℂ) I (fun w ↦ Φ (x₀, w)) (cov.cutoffCurrent J χ α) w
        ![(1 : ℂ), Complex.I]) * integralTopForm o β.val := by
  rw [← hΘ]
  exact SmoothForm.IsClosed.integralTopForm_mpullback_wedge_smul_mpullback_fst_add_mextDerivₗ
    ((SmoothForm.isClosed_def _).2 (hΘ ▸ hL.mextDeriv_cutoffCurrent hα hχ hχ₀)) o hΦ
    (hΘ ▸ hL.isCompact_preimage_tsupport_cutoffCurrent hα hχ₀ hχ₁ hΦ.continuous hK) x₀ K hβ η

end Tube

end CovariantDerivative.IsHermitianLine
