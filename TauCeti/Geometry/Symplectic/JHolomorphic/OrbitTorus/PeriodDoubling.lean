/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Basic
public import TauCeti.Geometry.Symplectic.JHolomorphic.Bifurcation.TwistSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight

import TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Bifurcation
import TauCeti.Topology.Algebra.Module.Determinant.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Period doubling of orbit tori

Let $`\varphi` be an area-preserving map of a surface. A periodic orbit $`\gamma` of $`\varphi` with
linearized return map $`P` gives an orbit torus $`S^1 \times \gamma` in $`S^1 \times Y_{\varphi}`,
with the four-twist signs {forward}`TauCeti.orbitTorusTwistSign` of $`P`: $`+` on the two sign
characters nontrivial on the circle $`S^1`, $`\operatorname{sgn} \det (1 - P)` on the trivial
character and $`\operatorname{sgn} \det (1 + P)` on the character $`\iota` nontrivial on $`\gamma`
only ({forward_lean (ns := TauCeti)}`ι = prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)` on
$`H_1(S^1 \times \gamma; \mathbb{Z}) = \mathbb{Z} \times \mathbb{Z}`). Taubes's count of embedded
tori is invariant under the bifurcations of a generic path. In a *period doubling* the sign of the
character $`\iota` reverses and a torus in twice the class appears, and the count is unchanged when
the new torus carries the signs of the double cover defined by $`\iota`
({name}`TauCeti.configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign`, which
takes these signs as hypotheses). This file derives them for orbit tori from the fixed-point index
of the plane return maps, assuming the finite-dimensional reduction that identifies the tori near
the bifurcation with those fixed points (not formalized here): the weights of the tori are
hypotheses, required to be the labels that the return maps prescribe.

Along a homotopy $`\varphi_{\tau}` of plane maps undergoing a period doubling
({name}`ContinuousMap.Homotopy.IsPeriodDoubling`), a fixed point $`p_0` of $`\varphi_0` with return
map $`P_0` becomes a fixed point $`p_1` of $`\varphi_1` with return map $`P_1`, and an orbit
$`\{q, \varphi_1(q)\}` of period two appears, with return map $`Q = D_2 D_1` the derivative of
$`\varphi_1^2` at $`q`. The fixed-point index gives
$`\operatorname{sgn} \det (1 - P_1) = \operatorname{sgn} \det (1 - P_0)`,
$`\operatorname{sgn} \det (1 + P_1) = -\operatorname{sgn} \det (1 + P_0)` and
$`\operatorname{sgn} \det (1 - Q) = \operatorname{sgn} \det (1 - P_0^2)`
({module}`TauCeti.Dynamics.PeriodicPts.PeriodDoubling.Basic`). Therefore

* the signs of the torus of $`p_1` are those of the torus of $`p_0` with the sign of $`\iota`
  reversed ({forward}`TauCeti.orbitTorusTwistSign_eq_update_neg`);
* the new torus of $`\{q, \varphi_1(q)\}` has the weight of the double cover of the torus of $`p_0`
  defined by $`\iota`, as soon as $`0 \le \det (1 + Q)`
  ({forward}`TauCeti.torusWeight_coverTwistSign_ker_orbitTorusTwistSign`). The untwisted sign of
  that double cover is $`\operatorname{sgn} \det (1 - P_0^2)`, and its twist index is $`0`, because
  the sign characters of the double cover that are restrictions are nontrivial on $`S^1`. The
  condition on $`\det (1 + Q)` is not implied by the index of the second iterates. It is implied by
  the index of the fourth iterates, which counts the four-fold covers of the torus of $`p_0`, when
  the fixed points of $`\varphi_{\tau}^4` in $`U` form a compact set and, at $`\tau = 0` and
  $`\tau = 1`, no orbit of period four passes through $`U`; for instance when no orbit of period
  four passes through $`U` along the homotopy
  ({name}`ContinuousMap.Homotopy.IsPeriodDoubling.det_one_add_comp_pos`). For a smooth family it
  also holds close to the bifurcation for another reason (see below): there $`Q` is close to $`P^2`
  for a return map $`P` with eigenvalue $`-1`, and $`\det (1 + P^2) = 2 + 2 (\det P)^2 > 0`
  ({name}`Matrix.det_one_add_sq_of_det_one_add_eq_zero`).

Together, the weighted count is unchanged when the torus of $`p_0` is replaced by the tori of $`p_1`
and of $`\{q, \varphi_1(q)\}`, all with the labels that their return maps prescribe, under these
conditions on the fourth iterates
({forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`). The sign
bookkeeping is the statement about return maps
{forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_sign_det`.

For instance an elliptic fixed point, of local series $`1 / (1 - t)`, becomes negative hyperbolic,
of series $`1 + t`, and sheds an elliptic orbit of period two, of series $`1 / (1 - t^2)`. Read
backwards, the same statement covers an orbit of period two dying into a fixed point.

*Flips of a smooth family.* For a family $`\varphi s` of plane maps, jointly $`C^3`, with a branch
of fixed points $`p(s)` undergoing a flip at $`t` in the sense of
{name}`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`, all of these conditions
follow from the derivatives of the family, with no hypothesis on the fourth iterates
({forward}`TauCeti.exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip`):
for parameters $`s_0` and $`s_1` near $`t` on the two sides of the flip, the signs of
$`\det (1 \mp D(\varphi s)_{p s})` and of $`\det (1 - Q)` come from the Jacobian signs of the flip
({name}`TauCeti.exists_mem_nhds_eventually_sign_det_periodDoubling`), and $`\det (1 + Q) > 0`
because the born orbit stays close to $`p(t)`
({name}`TauCeti.eventually_det_one_add_fderiv_comp_fderiv_pos`). So the count is the same with the
torus of $`p s_0` as with the tori of $`p s_1` and of the born orbit.

As in {module}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight`, the labels here are
those that the signs of $`\det (1 \mp P)` prescribe; that these are the determinant signs of the
twisted normal operators of the orbit tori is a separate comparison.

## Main results

* {forward}`TauCeti.orbitTorusTwistSign_eq_update_neg`: the signs of a torus whose return map passes
  through the eigenvalue $`-1`.
* {forward}`TauCeti.torusWeight_coverTwistSign_ker_orbitTorusTwistSign`: the weight of the double
  cover of an orbit torus defined by the character nontrivial on the orbit only.
* {forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_sign_det`: invariance of the count
  when the return maps have the signs of a period doubling.
* {forward}`TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`: invariance of
  the count under the period doubling of an orbit torus.
* {forward}`TauCeti.exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip`:
  invariance of the count across a flip of a smooth family of return maps.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893.
* E.-N. Ionel and T. H. Parker, _Gromov invariants and symplectic maps_, Math. Ann. 314 (1999),
  127--158.
* J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences 42, Springer, 1983, Section 3.5 (the flip
  bifurcation).
-/

public section

open Matrix Topology TopologicalSpace

namespace TauCeti

section Signs

variable {R : Type*} [CommRing R] [LinearOrder R] {P P₀ P₁ Q : Matrix (Fin 2) (Fin 2) R}

/-- *The signs of an orbit torus whose return map passes through the eigenvalue $`-1`.* If
$`\operatorname{sgn} \det (1 - P_1) = \operatorname{sgn} \det (1 - P_0)` and
$`\operatorname{sgn} \det (1 + P_1) = -\operatorname{sgn} \det (1 + P_0)`, then the signs that
{lean}`P₁` prescribes are those of {lean}`P₀` with the sign of the character $`\iota` nontrivial on
the orbit only reversed. -/
theorem orbitTorusTwistSign_eq_update_neg [DecidableEq (ℤ × ℤ →+ ZMod 2)]
    (h₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (h₂ : SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det) :
    orbitTorusTwistSign P₁ = Function.update (orbitTorusTwistSign P₀)
      (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1))
      (-orbitTorusTwistSign P₀ (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1))) := by
  rw [orbitTorusTwistSign_eq_update_update P₀, h₁, h₂,
    orbitTorusTwistSign_prodIntAddMonoidHomEquiv_zero_one, ← orbitTorusTwistSign_zero,
    Function.update_eq_self]

/-- *The weight of the double cover of an orbit torus along the orbit.* Let $`\iota` be the sign
character of $`S^1 \times \gamma` nontrivial on the orbit $`\gamma` only. If
$`\operatorname{sgn} \det (1 - Q) = \operatorname{sgn} \det (1 - P^2)` and {lean}`0 ≤ det (1 + Q)`,
then the torus with the signs that {lean}`Q` prescribes has the weight of the double cover defined
by $`\iota` of the torus with the signs that {lean}`P` prescribes: both have untwisted sign
$`\operatorname{sgn} \det (1 - P^2)` and twist index $`0`. -/
theorem torusWeight_coverTwistSign_ker_orbitTorusTwistSign [IsStrictOrderedRing R]
    (hQ : SignType.sign (1 - Q).det = SignType.sign (1 - P ^ 2).det) (hQ' : 0 ≤ (1 + Q).det) :
    torusWeight (decide (coverTwistSign (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).ker
        (orbitTorusTwistSign P) 0 = 1))
      (twistLabel ((AddSubgroup.finrank_eq_of_finiteIndex _).trans (by simp))
        (coverTwistSign (prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)).ker
          (orbitTorusTwistSign P))) =
      torusWeight (decide (orbitTorusTwistSign Q 0 = 1))
        (twistLabel (by simp) (orbitTorusTwistSign Q)) := by
  set ι := prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)
  set χ := prodIntAddMonoidHomEquiv (ZMod 2) (1, 0)
  have hι : ι ≠ 0 := fun h ↦ by simpa [ι] using DFunLike.congr_fun h (0, 1)
  have hχ₀ : χ ≠ 0 := fun h ↦ by simpa [χ] using DFunLike.congr_fun h (1, 0)
  have hχι : χ ≠ ι := fun h ↦ by simpa [χ, ι] using DFunLike.congr_fun h (1, 0)
  congr 1
  · -- The untwisted sign of the double cover is `sgn det (1 - P) * sgn det (1 + P)`.
    rw [coverTwistSign_ker_zero hι, orbitTorusTwistSign_prodIntAddMonoidHomEquiv_zero_one,
      ← orbitTorusTwistSign_sq_zero, orbitTorusTwistSign_zero (P ^ 2), orbitTorusTwistSign_zero Q,
      hQ]
  · -- The twist indices vanish: `χ` and `χ + ι` are nontrivial on the circle.
    refine Fin.ext ?_
    rw [val_twistLabel, val_twistLabel, twistIndex_coverTwistSign_ker (by simp) hι hχ₀ hχι,
      twistIndex_orbitTorusTwistSign, orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simp [χ]),
      orbitTorusTwistSign_eq_one_of_apply_ne_zero _ (by simp [χ, ι])]
    simp [not_lt.2 hQ']

end Signs

variable {ι G : Type*} [AddCommGroup G] {r : ι → ι → Prop} {cls : ι → G} {w : ι → ℕ → ℤ}
  {s : Set ι} {A : G} {ω : G →+ ℝ}

/-- *Period doubling of an orbit torus, in terms of the return maps.* Let {lean}`P₀`, {lean}`P₁` and
{lean}`Q` be $`2 \times 2` return maps with {lean}`det (1 - P₀) ≠ 0` and {lean}`det (1 + P₀) ≠ 0`,
such that $`\operatorname{sgn} \det (1 - P_1) = \operatorname{sgn} \det (1 - P_0)` and
$`\operatorname{sgn} \det (1 + P_1) = -\operatorname{sgn} \det (1 + P_0)`, while
$`\operatorname{sgn} \det (1 - Q) = \operatorname{sgn} \det (1 - P_0^2)` and
{lean}`det (1 + Q) ≥ 0`. Let {lean}`c`, {lean}`c'` and {lean}`d` be tori outside {lean}`s` weighted
by the labels that {lean}`P₀`, {lean}`P₁` and {lean}`Q` prescribe: {lean}`c'` of the class of
{lean}`c` and {lean}`d` of twice that class, compatible with each other and with the same
compatibility with the candidates of {lean}`s` as {lean}`c`. If the candidates have positive area
{lean}`ω`, with finitely many of area at most {lean}`ω A`, then replacing {lean}`c` by {lean}`c'`
and {lean}`d` does not change the count in class {lean}`A`. -/
theorem configurationCount_insert_eq_insert_insert_of_sign_det {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {P₀ P₁ Q : Matrix (Fin 2) (Fin 2) R}
    (hsub : (1 - P₀).det ≠ 0) (hadd : (1 + P₀).det ≠ 0)
    (h₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (h₂ : SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det)
    (hQ : SignType.sign (1 - Q).det = SignType.sign (1 - P₀ ^ 2).det) (hQ' : 0 ≤ (1 + Q).det)
    {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight (decide (orbitTorusTwistSign P₀ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₀)))
    (hwc' : w c' = torusWeight (decide (orbitTorusTwistSign P₁ 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign P₁)))
    (hwd : w d = torusWeight (decide (orbitTorusTwistSign Q 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign Q)))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  classical
  set ι₀ := prodIntAddMonoidHomEquiv (ZMod 2) (0, 1)
  have hι₀ : ι₀ ≠ 0 := fun h ↦ by simpa [ι₀] using DFunLike.congr_fun h (0, 1)
  have ht := (forall_orbitTorusTwistSign_ne_zero_iff _).2 ⟨hsub, hadd⟩
  refine configurationCount_insert_eq_insert_insert_of_eq_torusWeight_coverTwistSign (by simp)
    hc hc' hd hr hcls' hclsd hcomp' hcompd ht hι₀ hwc ?_ ?_ hpos hfin
  · rw [hwc', orbitTorusTwistSign_eq_update_neg h₁ h₂]
  · rw [hwd]
    exact (torusWeight_coverTwistSign_ker_orbitTorusTwistSign hQ hQ').symm

/-- {name}`TauCeti.configurationCount_insert_eq_insert_insert_of_sign_det` for return maps of the
plane given as continuous linear maps {lean}`P₀`, {lean}`P₁` and $`Q =` {lean}`D₂ ∘L D₁`, with
weights read through their matrices. -/
private theorem configurationCount_insert_eq_insert_insert_of_sign_det_clm
    {P₀ P₁ D₁ D₂ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hsub : (1 - P₀).det ≠ 0) (hadd : (1 + P₀).det ≠ 0)
    (h₁ : SignType.sign (1 - P₁).det = SignType.sign (1 - P₀).det)
    (h₂ : SignType.sign (1 + P₁).det = -SignType.sign (1 + P₀).det)
    (hQ : SignType.sign (1 - D₂ ∘L D₁).det = SignType.sign (1 - P₀ ∘L P₀).det)
    (hQ' : 0 ≤ (1 + D₂ ∘L D₁).det)
    {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc' : w c' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  -- Read the determinants and the weights through the matrices of the maps.
  simp only [ContinuousLinearMap.det_one_sub_eq_det_one_sub_toMatrix',
    ContinuousLinearMap.det_one_add_eq_det_one_add_toMatrix', ContinuousLinearMap.toLinearMap_comp,
    LinearMap.toMatrix'_comp] at h₁ h₂ hQ hQ' hsub hadd hwd
  rw [← sq] at hQ
  exact configurationCount_insert_eq_insert_insert_of_sign_det hsub hadd h₁ h₂ hQ hQ' hc hc' hd hr
    hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin

/-- *Period doubling of an orbit torus leaves the count unchanged.* Let $`\varphi_{\tau}` be a
homotopy of maps of the plane undergoing a period doubling on {lean}`U`
({name}`ContinuousMap.Homotopy.IsPeriodDoubling`), from the fixed point {lean}`p₀` of {lean}`φ₀`,
with derivative {lean}`P₀`, to the fixed point {lean}`p₁` of {lean}`φ₁`, with derivative {lean}`P₁`,
and the orbit $`\{q, \varphi_1(q)\}` of period two of {lean}`φ₁`, with derivatives {lean}`D₁` at
{lean}`q` and {lean}`D₂` at {lean}`φ₁ q`, all nondegenerate as fixed points of the fourth iterates,
and suppose that the points $`(\tau, z)` of $`[0, 1] \times U` with $`\varphi_{\tau}^4 z = z` form a
compact set, every point of {lean}`U` fixed by $`\varphi_0^4` is fixed by $`\varphi_0^2`, and every
point of {lean}`U` fixed by $`\varphi_1^4` is fixed by $`\varphi_1^2`, as holds for instance when no
orbit of period four passes through {lean}`U` along the homotopy. Let {lean}`c`, {lean}`c'` and
{lean}`d` be tori outside {lean}`s` weighted by the labels that the return maps {lean}`P₀`,
{lean}`P₁` and $`D_2 D_1` prescribe: {lean}`c'` of the class of {lean}`c` and {lean}`d` of twice
that class, compatible with each other and with the same compatibility with the candidates of
{lean}`s` as {lean}`c`. If the candidates have positive area {lean}`ω`, with finitely many of area
at most {lean}`ω A`, then replacing {lean}`c` by {lean}`c'` and {lean}`d` does not change the count
in class {lean}`A`. -/
theorem configurationCount_insert_eq_insert_insert_of_isPeriodDoubling
    {φ₀ φ₁ : C(Fin 2 → ℝ, Fin 2 → ℝ)} {Φ : φ₀.Homotopy φ₁} {U : Opens (Fin 2 → ℝ)}
    {p₀ p₁ q : Fin 2 → ℝ} (hΦ : Φ.IsPeriodDoubling U p₀ p₁ q)
    (hK : IsCompact {x : unitInterval × U |
      Φ (x.1, Φ (x.1, Φ (x.1, Φ (x.1, (x.2 : Fin 2 → ℝ))))) = x.2})
    (h₀ : ∀ z ∈ U, φ₀ (φ₀ (φ₀ (φ₀ z))) = z → φ₀ (φ₀ z) = z)
    (h₁ : ∀ z ∈ U, φ₁ (φ₁ (φ₁ (φ₁ z))) = z → φ₁ (φ₁ z) = z)
    {P₀ P₁ D₁ D₂ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ} (hP₀ : HasFDerivAt φ₀ P₀ p₀)
    (hP₁ : HasFDerivAt φ₁ P₁ p₁) (hD₁ : HasFDerivAt φ₁ D₁ q) (hD₂ : HasFDerivAt φ₁ D₂ (φ₁ q))
    (hP₀' : (1 - (P₀ ∘L P₀) ∘L (P₀ ∘L P₀)).det ≠ 0)
    (hP₁' : (1 - (P₁ ∘L P₁) ∘L (P₁ ∘L P₁)).det ≠ 0)
    (hD : (1 - (D₂ ∘L D₁) ∘L (D₂ ∘L D₁)).det ≠ 0)
    {c c' d : ι} (hc : c ∉ s) (hc' : c' ∉ s) (hd : d ∉ s)
    (hr : r c' d ∧ r d c') (hcls' : cls c' = cls c) (hclsd : cls d = 2 • cls c)
    (hcomp' : ∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c)
    (hcompd : ∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c)
    (hwc : w c = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₀ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwc' : w c' = torusWeight
      (decide (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp)
        (orbitTorusTwistSign (LinearMap.toMatrix' (P₁ : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hwd : w d = torusWeight
      (decide (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
      (twistLabel (by simp) (orbitTorusTwistSign
        (LinearMap.toMatrix' ((D₂ ∘L D₁ : (Fin 2 → ℝ) →L[ℝ] _) : (Fin 2 → ℝ) →ₗ[ℝ] _)))))
    (hpos : ∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e))
    (hfin : {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite) :
    configurationCount r cls w (insert c s) A =
      configurationCount r cls w (insert c' (insert d s)) A := by
  -- `det (1 + D₂ D₁) ≥ 0`, from the fixed-point index of the fourth iterates.
  have hD' := (hΦ.det_one_add_comp_pos hK h₀ h₁ hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD).le
  -- The points are nondegenerate fixed points of the second iterates.
  replace hP₀' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀'
  replace hP₁' := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁'
  replace hD := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hD
  -- The signs of the return maps, from the fixed-point index.
  have h₂ := hΦ.sign_det_one_add_eq_neg hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD
  have h₃ := hΦ.sign_det_one_sub_comp_eq hP₀ hP₁ hD₁ hD₂ hP₀' hP₁' hD
  -- The torus of `p₀` is nondegenerate, since `det (1 - P₀) ≠ 0` and `det (1 + P₀) ≠ 0`.
  have hsub := ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₀'
  have hadd := ContinuousLinearMap.det_one_add_ne_zero_of_comp_self hP₀'
  have h₁ := hΦ.sign_det_one_sub_eq hP₀ hP₁ hsub
    (ContinuousLinearMap.det_one_sub_ne_zero_of_comp_self hP₁')
  exact configurationCount_insert_eq_insert_insert_of_sign_det_clm hsub hadd h₁ h₂ h₃ hD' hc hc' hd
    hr hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin


/-- *A flip of the return maps leaves the count unchanged.* Let $`\varphi s` be a family of maps of
the plane, jointly $`C^3` near {lean}`(t, p t)`, with a $`C^3` branch of fixed points
{lean}`∀ s, φ s (p s) = p s`, undergoing a flip at {lean}`t`
({name}`TauCeti.exists_mem_nhds_setOf_apply_apply_eq_self_periodDoubling`):
$`P = D(\varphi t)_{p t}` has $`P - 1` bijective, the kernel of $`P + 1` is the line through
{lean}`v` and its range the kernel of {lean}`ψ`, $`P a - a = D^2(\varphi t)_{p t} (v, v)`, and

$`\kappa = (\psi(D^3(\varphi t)_{p t}(v, v, v)) - 3 \psi(D^2(\varphi t)_{p t}(a, v))) \cdot \psi(\partial_s D(\varphi s)_{p s} v) \ne 0`.

There is a neighbourhood $`U` of {lean}`p t` such that, for $`s_0` and $`s_1` near {lean}`t` on the
two sides of the flip, $`\kappa (s_0 - t) > 0 > \kappa (s_1 - t)`, the only point of $`U` fixed by
$`\varphi s_0 \circ \varphi s_0` is $`p s_0`, the points of $`U` fixed by
$`\varphi s_1 \circ \varphi s_1` are $`p s_1` and an orbit $`\{q, (\varphi s_1)(q)\}` of period two,
and the following holds. Let $`c`, $`c'` and $`d` be tori outside {lean}`s` weighted by the labels
that the return maps $`D(\varphi s_0)_{p s_0}`, $`D(\varphi s_1)_{p s_1}` and
$`D(\varphi s_1)_{\varphi s_1 q} \circ D(\varphi s_1)_q` prescribe: $`c'` of the class of $`c` and
$`d` of twice that class, compatible with each other and with the same compatibility with the
candidates of {lean}`s` as $`c`. If the candidates have positive area {lean}`ω`, with finitely many
of area at most {lean}`ω A`, then replacing $`c` by $`c'` and $`d` does not change the count in
class {lean}`A`.

Unlike {name}`TauCeti.configurationCount_insert_eq_insert_insert_of_isPeriodDoubling`, the
hypotheses concern only the smooth family, its branch of fixed points and its derivatives at the
flip point: no condition on the fourth iterates and no sign or nondegeneracy of the return maps at
$`s_0` and $`s_1` is assumed. -/
theorem exists_mem_nhds_eventually_configurationCount_insert_eq_insert_insert_of_flip
    {φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ} {p : ℝ → Fin 2 → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 3 (Function.uncurry φ) (t, p t)) (hp : ContDiffAt ℝ 3 p t)
    (hfix : ∀ᶠ s in 𝓝 t, φ s (p s) = p s)
    (h1 : Function.Bijective ((fderiv ℝ (φ t) (p t) - 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) → Fin 2 → ℝ)) {v : Fin 2 → ℝ}
    (hker : LinearMap.ker ((fderiv ℝ (φ t) (p t) + 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = ℝ ∙ v)
    {ψ : StrongDual ℝ (Fin 2 → ℝ)}
    (hrange : LinearMap.range ((fderiv ℝ (φ t) (p t) + 1 : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) :
      (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) = LinearMap.ker (ψ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    {a : Fin 2 → ℝ} (ha : fderiv ℝ (φ t) (p t) a - a = fderiv ℝ (fderiv ℝ (φ t)) (p t) v v)
    (hκ : (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
      3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
        ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) ≠ 0) :
    ∃ U ∈ 𝓝 (p t), ∀ᶠ s₀ in 𝓝 t, ∀ᶠ s₁ in 𝓝 t,
      0 < (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₀ - t) →
      (ψ (fderiv ℝ (fderiv ℝ (fderiv ℝ (φ t))) (p t) v v v) -
          3 * ψ (fderiv ℝ (fderiv ℝ (φ t)) (p t) a v)) *
          ψ (deriv (fun r ↦ fderiv ℝ (φ r) (p r) v) t) * (s₁ - t) < 0 →
      {x ∈ U | φ s₀ (φ s₀ x) = x} = {p s₀} ∧
      ∃ q, φ s₁ q ≠ q ∧ {x ∈ U | φ s₁ (φ s₁ x) = x} = {p s₁, q, φ s₁ q} ∧
        ∀ c c' d : ι, c ∉ s → c' ∉ s → d ∉ s → r c' d ∧ r d c' → cls c' = cls c →
          cls d = 2 • cls c → (∀ e ∈ s, r c' e ∧ r e c' ↔ r c e ∧ r e c) →
          (∀ e ∈ s, r d e ∧ r e d ↔ r c e ∧ r e c) →
          w c = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₀) (p s₀) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₀) (p s₀) : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w c' = torusWeight (decide (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₁) (p s₁) : (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign
              (LinearMap.toMatrix' (fderiv ℝ (φ s₁) (p s₁) : (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          w d = torusWeight (decide (orbitTorusTwistSign (LinearMap.toMatrix'
              ((fderiv ℝ (φ s₁) (φ s₁ q) ∘L fderiv ℝ (φ s₁) q : (Fin 2 → ℝ) →L[ℝ] _) :
                (Fin 2 → ℝ) →ₗ[ℝ] _)) 0 = 1))
            (twistLabel (by simp) (orbitTorusTwistSign (LinearMap.toMatrix'
              ((fderiv ℝ (φ s₁) (φ s₁ q) ∘L fderiv ℝ (φ s₁) q : (Fin 2 → ℝ) →L[ℝ] _) :
                (Fin 2 → ℝ) →ₗ[ℝ] _)))) →
          (∀ e ∈ insert c (insert c' (insert d s)), 0 < ω (cls e)) →
          {e ∈ insert c (insert c' (insert d s)) | ω (cls e) ≤ ω A}.Finite →
          configurationCount r cls w (insert c s) A =
            configurationCount r cls w (insert c' (insert d s)) A := by
  obtain ⟨U, hU, hconv, h⟩ :=
    exists_mem_nhds_eventually_sign_det_periodDoubling hφ hp hfix h1 hker hrange ha hκ
  -- `D(φ t)_{p t}` has eigenvalue `-1`, so the born orbit has `det (1 + Q) > 0` near `(t, p t)`.
  have hv : v ≠ 0 := by
    rintro rfl
    simp at hκ
  have hP : (1 + fderiv ℝ (φ t) (p t)).det = 0 := by
    rw [add_comm, ContinuousLinearMap.det]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 (by rw [hker]; simpa using hv)
  obtain ⟨δ, hδ, hQδ⟩ := Metric.eventually_nhds_iff.1
    (eventually_det_one_add_fderiv_comp_fderiv_pos (hφ.of_le (by norm_num)) hfix.self_of_nhds hP)
  refine ⟨U, hU, ?_⟩
  filter_upwards [h] with s₀ hs₀
  filter_upwards [hs₀, hconv _ (Metric.ball_mem_nhds (p t) hδ), Metric.ball_mem_nhds t hδ]
    with s₁ hs₁ hball hst h₀ hlt
  obtain ⟨hset₀, q, hq, hset, hsub, hadd, h₁, h₂, h₃⟩ := hs₁ h₀ hlt
  refine ⟨hset₀, q, hq, hset,
    fun c c' d hc hc' hd hr hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin ↦ ?_⟩
  have hqU : q ∈ {x ∈ U | φ s₁ (φ s₁ x) = x} := by
    rw [hset]
    exact Or.inr (Or.inl rfl)
  have hQ := hQδ (show dist (s₁, q) (t, p t) < δ by
    rw [Prod.dist_eq]
    exact max_lt hst (hball hqU))
  exact configurationCount_insert_eq_insert_insert_of_sign_det_clm hsub hadd h₁ h₂ h₃ hQ.le hc hc'
    hd hr hcls' hclsd hcomp' hcompd hwc hwc' hwd hpos hfin

end TauCeti
