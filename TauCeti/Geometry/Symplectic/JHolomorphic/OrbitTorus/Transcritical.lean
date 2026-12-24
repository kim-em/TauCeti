/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.Transcritical
public import TauCeti.Geometry.Symplectic.JHolomorphic.ConfigurationCount
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbit tori at a transcritical resonance

Let $`\varphi` be an area-preserving map of a surface. A periodic orbit $`\gamma` of $`\varphi` with
linearized return map $`Q` gives an orbit torus $`S^1 \times \gamma` in $`S^1 \times Y_{\varphi}`,
with the four-twist signs {forward}`TauCeti.orbitTorusTwistSign` of $`Q`: $`+` on the two sign
characters nontrivial on the circle $`S^1`, $`\operatorname{sgn} \det (1 - Q)` on the trivial
character and $`\operatorname{sgn} \det (1 + Q)` on the character nontrivial on $`\gamma` only.
Taubes's count of embedded tori is invariant under the bifurcations of a generic path. This file
treats the _transcritical resonance_ of period $`m \ge 2`
({name}`ContinuousMap.Homotopy.IsTranscritical`): an orbit of period $`m` crosses a fixed point
whose return map passes through a primitive $`m`-th root of unity (an elliptic fixed point when
$`m \ge 3`), as happens generically for $`m = 3`. As in
{module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodDoubling`, it assumes
the finite-dimensional reduction that identifies the tori near the bifurcation with the fixed points
of the plane return maps (not formalized here): the weights of the tori are hypotheses, required to
be the labels that the return maps prescribe.

The fixed-point index of the $`m`-th iterate gives
$`\operatorname{sgn} \det (1 - Q_1) = \operatorname{sgn} \det (1 - Q_0)` for the return maps $`Q_0`
and $`Q_1` of the orbit before and after the crossing
({name}`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq`). That index does not see the
signs of $`\det (1 + Q)`, but the index of the $`2 m`-th iterate, which counts the double covers of
the tori, does: when the points $`(\tau, z)` fixed by the square
$`z \mapsto \Phi (\tau, \Phi (\tau, z))` of the homotopy $`\Phi` of $`m`-th iterates form a compact
set and, at both ends, every point fixed by the $`2 m`-th iterate is fixed by the $`m`-th, it gives
$`\operatorname{sgn} \det (1 + Q_1) = \operatorname{sgn} \det (1 + Q_0)`
({name}`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq`). This covers $`m = 2` as well.
So the torus of the orbit keeps all four of its labels
({forward}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`), and the weighted count is unchanged
when it is replaced by the torus of the orbit after the crossing
({forward}`TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`). For $`m \ge 3` the
signs of $`\det (1 + Q)` are moreover expected to be positive on both sides close to the
bifurcation, for another reason (not formalized here and not used): there $`Q` is close to $`P^m`
for a return map $`P` of the fixed point whose eigenvalues are two distinct conjugate primitive
$`m`-th roots of unity, so $`P` is diagonalizable over $`\mathbb{C}` and $`P^m = 1`, and
$`\det (1 + Q) > 0` for every $`Q` close to the identity
({name (scope := "TauCeti.Topology.Instances.Matrix")}`Matrix.eventually_det_one_add_pos`). The
indices of the $`m`-th and $`2 m`-th iterates only show that the fixed point keeps the sign of
$`\det (1 - P^m)` ({name}`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_pow_eq`), which is
not a label of its torus. When the homotopy of $`m`-th iterates is $`\tau \mapsto \varphi_{\tau}^m`
for a homotopy $`\Psi` of maps, the indices of $`\varphi_{\tau}` and $`\varphi_{\tau}^2` see the
fixed point alone and give the signs of $`\det (1 - P)` and $`\det (1 + P)`, so the torus of the
fixed point keeps its four labels as well
({forward}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical_iterate`). Then the weighted count is
unchanged when both tori, of the fixed point and of the orbit, are replaced by those after the
crossing ({forward}`TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isTranscritical`).
This needs no comparison of the torus of either one before the crossing with that of the other after
it ({name}`TauCeti.configurationCount_insert_insert_eq_insert_insert`). For $`m \ge 3` the fixed
point is generically elliptic on both sides, of label $`(+, 0)` and local series $`1 / (1 - t)`, but
only the equality of the labels is used. For instance, at $`m = 3` a positive hyperbolic orbit, of
label $`(-, 0)` and local series $`1 - t`, passes through an elliptic fixed point and remains
positive hyperbolic.

As in {module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are
those that the signs of $`\det (1 \mp Q)` prescribe; that these are the determinant signs of the
twisted normal operators of the orbit tori is a separate comparison.

## Main results

* {forward}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`,
  {forward}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical_iterate`: the orbit and the fixed
  point keep their four-twist signs.
* {forward}`TauCeti.configurationCount_insert_eq_insert_of_isTranscritical`: invariance of the count
  under a transcritical resonance of an orbit torus.
* {forward}`TauCeti.configurationCount_insert_insert_eq_insert_insert_of_isTranscritical`:
  invariance of the count when the tori of both the fixed point and the orbit are replaced.

## References

* K. R. Meyer, _Generic bifurcation of periodic points_, Trans. Amer. Math. Soc. 149 (1970),
  95--107.
* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158.
-/

public section

open TopologicalSpace

namespace TauCeti

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G}

/-- *The orbit keeps its four-twist signs at a transcritical resonance.* Let {lean}`φ₀` and
{lean}`φ₁` be maps of the plane and let a homotopy {lean}`Φ` from $`\varphi_0^m` to $`\varphi_1^m`
be a transcritical resonance on {lean}`U` ({name}`ContinuousMap.Homotopy.IsTranscritical`), from the
fixed point {lean}`p₀` and the orbit of {lean}`q₀` of {lean}`φ₀` to the fixed point {lean}`p₁` and
the orbit of {lean}`q₁` of {lean}`φ₁`. Suppose moreover that the points $`(\tau, z)` of
$`[0, 1] \times U` fixed by $`z \mapsto \Phi (\tau, \Phi (\tau, z))` form a compact set and that, at
both ends, every point of {lean}`U` fixed by the $`2 m`-th iterate is fixed by the {lean}`m`-th. Let
{lean}`P₀` and {lean}`P₁` be the derivatives of {lean}`φ₀` and {lean}`φ₁` at the fixed points and
{lean}`Q₀` and {lean}`Q₁` those of $`\varphi_0^m` at {lean}`q₀` and $`\varphi_1^m` at {lean}`q₁`,
all nondegenerate as fixed points of the $`2 m`-th iterates. Then {lean}`Q₀` and {lean}`Q₁`
prescribe the same signs: the fixed-point indices of the {lean}`m`-th and $`2 m`-th iterates give
the signs of $`\det (1 - Q)` and $`\det (1 + Q)`. -/
theorem orbitTorusTwistSign_eq_of_isTranscritical {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΦ : Φ.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) :
    orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
      orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) := by
  -- The orbit keeps the signs of `det (1 - Q)` and `det (1 + Q)`, by the fixed-point index of the
  -- `m`-th and `2 m`-th iterates.
  have hs₁ := hΦ.sign_det_one_sub_eq hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')
  exact orbitTorusTwistSign_toMatrix'_eq_of_sign_det_eq hs₁
    (hΦ.sign_det_one_add_eq hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')

/-- *The fixed point keeps its four-twist signs at a transcritical resonance* of the iterates
$`\tau \mapsto \varphi_{\tau}^m` of a homotopy {lean}`Ψ` of maps of the plane, under the hypotheses
of {name}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical` with weaker nondegeneracy: the fixed
points need only be nondegenerate for $`\varphi_{\tau}^2` and the orbits for $`\varphi_{\tau}^m`.
Then the derivatives {lean}`P₀` and {lean}`P₁` of {lean}`φ₀` and {lean}`φ₁` at the fixed points
prescribe the same signs. The fixed-point indices of $`\varphi_{\tau}` and $`\varphi_{\tau}^2` give
the signs of $`\det (1 - P)` and $`\det (1 + P)`
({name}`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_sub_eq_of_iterate`,
{name}`ContinuousMap.Homotopy.IsTranscritical.sign_det_one_add_eq_of_iterate`). -/
theorem orbitTorusTwistSign_eq_of_isTranscritical_iterate {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)}
    {Ψ : φ₀.Homotopy φ₁} {m : ℕ} {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ}
    (hΨ : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - P₀ ∘L P₀).det ≠ 0)
    (hP₁' : (1 - P₁ ∘L P₁).det ≠ 0) (hQ₀' : (1 - Q₀).det ≠ 0) (hQ₁' : (1 - Q₁).det ≠ 0) :
    orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) =
      orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) :=
  -- The fixed point keeps the signs of `det (1 - P)` and `det (1 + P)`, by the fixed-point index of
  -- `φ_τ` and `φ_τ^[2]`.
  orbitTorusTwistSign_toMatrix'_eq_of_sign_det_eq
    (hΨ.sign_det_one_sub_eq_of_iterate hP₀ hP₁
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀')
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'))
    (hΨ.sign_det_one_add_eq_of_iterate hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀' hP₁' hQ₀' hQ₁')

/-- *A transcritical resonance of an orbit torus leaves the count unchanged.* Under the hypotheses
of {name}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`, let {lean}`d₀` and {lean}`d₁` be tori
outside {lean}`s`, of the same class and with the same compatibility with the candidates of
{lean}`s`, weighted by the labels that {lean}`Q₀` and {lean}`Q₁` prescribe. Then replacing
{lean}`d₀` by {lean}`d₁` does not change the count in any class. -/
theorem configurationCount_insert_eq_insert_of_isTranscritical
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {m : ℕ}
    {Φ : (⟨φ₀^[m], φ₀.continuous.iterate m⟩ : C(Fin 2 → ℝ, Fin 2 → ℝ)).Homotopy
      ⟨φ₁^[m], φ₁.continuous.iterate m⟩}
    {U : Opens (Fin 2 → ℝ)} {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΦ : Φ.IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U | Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) {d₀ d₁ : ι} (hd₀ : d₀ ∉ s)
    (hd₁ : d₁ ∉ s) (hcls : cls d₁ = cls d₀) (hcomp : ∀ e ∈ s, r d₁ e ∧ r e d₁ ↔ r d₀ e ∧ r e d₀)
    (hw₀ : w d₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hw₁ : w d₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _))))) :
    configurationCount r cls w (insert d₀ s) A = configurationCount r cls w (insert d₁ s) A := by
  -- The two tori carry the same four signs, hence the same weights.
  have hw : w d₁ = w d₀ := by
    rw [hw₀, hw₁, orbitTorusTwistSign_eq_of_isTranscritical hΦ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁ hP₀'
      hP₁' hQ₀' hQ₁']
  exact (configurationCount_insert_eq_insert hd₀ hd₁ hcls hw hcomp).symm

/-- *A transcritical resonance leaves the count unchanged, with the torus of the fixed point.* Let
{lean}`Ψ` be a homotopy of maps $`\varphi_{\tau}` of the plane whose iterates
$`\tau \mapsto \varphi_{\tau}^m` form a transcritical resonance on {lean}`U`, under the hypotheses
of {name}`TauCeti.orbitTorusTwistSign_eq_of_isTranscritical`. Let {lean}`c₀`, {lean}`c₁` be the tori
of the fixed points {lean}`p₀` and {lean}`p₁`, weighted by the labels that {lean}`P₀` and {lean}`P₁`
prescribe, and {lean}`d₀`, {lean}`d₁` those of the orbits of {lean}`q₀` and {lean}`q₁`, weighted by
the labels that {lean}`Q₀` and {lean}`Q₁` prescribe, all outside {lean}`s`. Suppose that
$`c_0 \ne d_0` and $`c_1 \ne d_1`, that {lean}`c₁` has the class of {lean}`c₀` and {lean}`d₁` that
of {lean}`d₀`, that {lean}`c₁` and {lean}`d₁` have the compatibility with the candidates of
{lean}`s` of {lean}`c₀` and {lean}`d₀`, and that {lean}`c₁` and {lean}`d₁` are compatible exactly
when {lean}`c₀` and {lean}`d₀` are. Then replacing {lean}`c₀` and {lean}`d₀` by {lean}`c₁` and
{lean}`d₁` does not change the count in any class. -/
theorem configurationCount_insert_insert_eq_insert_insert_of_isTranscritical
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Ψ : φ₀.Homotopy φ₁} {m : ℕ} {U : Opens (Fin 2 → ℝ)}
    {p₀ p₁ q₀ q₁ : Fin 2 → ℝ} (hΨ : (Ψ.iterate m).IsTranscritical U p₀ p₁ q₀ q₁)
    (hK : IsCompact {x : unitInterval × U |
      Ψ.iterate m (x.1, Ψ.iterate m (x.1, (x.2 : Fin 2 → ℝ))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀^[2 * m] z = z → φ₀^[m] z = z)
    (h₁ : ∀ z ∈ U, φ₁^[2 * m] z = z → φ₁^[m] z = z)
    {P₀ P₁ Q₀ Q₁ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hφ₀ : ∀ i, DifferentiableAt ℝ φ₀ (φ₀^[i] q₀))
    (hφ₁ : ∀ i, DifferentiableAt ℝ φ₁ (φ₁^[i] q₁)) (hQ₀ : HasFDerivAt φ₀^[m] Q₀ q₀)
    (hQ₁ : HasFDerivAt φ₁^[m] Q₁ q₁) (hP₀' : (1 - (P₀ ^ m) ∘L (P₀ ^ m)).det ≠ 0)
    (hP₁' : (1 - (P₁ ^ m) ∘L (P₁ ^ m)).det ≠ 0) (hQ₀' : (1 - Q₀ ∘L Q₀).det ≠ 0)
    (hQ₁' : (1 - Q₁ ∘L Q₁).det ≠ 0) {c₀ c₁ d₀ d₁ : ι} (hc₀ : c₀ ∉ s) (hc₁ : c₁ ∉ s)
    (hd₀ : d₀ ∉ s) (hd₁ : d₁ ∉ s) (hc₀d₀ : c₀ ≠ d₀) (hc₁d₁ : c₁ ≠ d₁)
    (hclsc : cls c₁ = cls c₀) (hclsd : cls d₁ = cls d₀)
    (hcompc : ∀ e ∈ s, r c₁ e ∧ r e c₁ ↔ r c₀ e ∧ r e c₀)
    (hcompd : ∀ e ∈ s, r d₁ e ∧ r e d₁ ↔ r d₀ e ∧ r e d₀)
    (hr : r c₁ d₁ ∧ r d₁ c₁ ↔ r c₀ d₀ ∧ r d₀ c₀)
    (hwc₀ : w c₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc₁ : w c₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd₀ : w d₀ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd₁ : w d₁ = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (Q₁ : (Fin 2 → ℝ) →ₗ[ℝ] _))))) :
    configurationCount r cls w (insert c₀ (insert d₀ s)) A =
      configurationCount r cls w (insert c₁ (insert d₁ s)) A := by
  -- Both pairs of tori carry the same four signs, hence the same weights.
  have hwc : w c₁ = w c₀ := by
    rw [hwc₀, hwc₁, orbitTorusTwistSign_eq_of_isTranscritical_iterate hΨ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁
      hQ₀ hQ₁
      (ne_zero_of_dvd_ne_zero hP₀' (P₀.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow m))
      (ne_zero_of_dvd_ne_zero hP₁' (P₁.det_one_sub_comp_self_dvd_det_one_sub_pow_comp_pow m))
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₀')
      (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hQ₁')]
  have hwd : w d₁ = w d₀ := by
    rw [hwd₀, hwd₁, orbitTorusTwistSign_eq_of_isTranscritical hΨ hK h₀ h₁ hP₀ hP₁ hφ₀ hφ₁ hQ₀ hQ₁
      hP₀' hP₁' hQ₀' hQ₁']
  exact (configurationCount_insert_insert_eq_insert_insert hc₀ hc₁ hd₀ hd₁ hc₀d₀ hc₁d₁
    hclsc hclsd hwc hwd hcompc hcompd hr).symm

end TauCeti
