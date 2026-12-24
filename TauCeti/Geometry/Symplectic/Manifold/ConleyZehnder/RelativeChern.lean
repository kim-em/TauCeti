/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Maslov
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.LoopFrame
public import TauCeti.Geometry.Symplectic.Manifold.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# Conley–Zehnder indices and the relative first Chern number of cylinders and pairs of pants

Let $`(M, \sigma)` be a manifold with a two-form, $`J` an almost complex structure on $`M`, and $`u`
a map of the cylinder $`[0, 1] \times S^1` to $`M`, read as a map of the unit square with
$`u(s, 1) = u(s, 0)`. Its two ends are the loops $`\gamma_0 t = u (0, t)` and
$`\gamma_1 t = u (1, t)`. Along each end $`\gamma_i` let $`\chi_i` be a _unitary frame_ of the
tangent bundle with model a complex inner product space $`G`: a periodic symplectic frame
({name}`TauCeti.SmoothTwoForm.IsSymplecticFrame`) carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to $`\sigma`, which is complex linear
for $`J`, $`\chi_i(t)(i v) = J(\chi_i(t)(v))`. Through $`J`, these frames are frames of the complex
vector bundle $`(TM, J)` along the two ends, and they determine

* the *relative first Chern number* $`c_1^{\chi}(u)` of $`(TM, J)` along the cylinder relative to
  them, {name}`TauCeti.cylinderClutchingNumber`;
* for continuous families $`\Phi_i(t) : T_{\gamma_i 0} M \simeq T_{\gamma_i t} M` of linear maps
  preserving $`\sigma`, such as the linearized flows along the asymptotic orbits of a Floer
  cylinder, the *Conley–Zehnder indices* $`\operatorname{CZ}^{\chi}(\Phi_i)` of $`\Phi_i` read in
  $`\chi_i` ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex`).

Each of these numbers depends on the frames, but their combination

$`2 c_1^{\chi}(u) + \operatorname{CZ}^{\chi}(\Phi_1) - \operatorname{CZ}^{\chi}(\Phi_0)`

does not
({forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`).
This is the cancellation which makes the right-hand side of the Riemann–Roch formula for
Cauchy–Riemann operators on surfaces with cylindrical ends, a combination of $`n` times the Euler
characteristic of the punctured surface, $`2 c_1^{\tau}(E)` and the Conley–Zehnder indices of the
ends read in the trivializations $`\tau`, independent of $`\tau`; the cylinder has Euler
characteristic $`0`. When the frames along the two ends are the ends of one such frame over the
whole cylinder, the relative first Chern number vanishes, and the invariant is the difference
$`\operatorname{CZ}(\Phi_1) - \operatorname{CZ}(\Phi_0)` of the indices read in that frame
({forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub`).

The proof compares the two laws of change of frame. Let $`\chi'_i` be other unitary frames along the
ends. They differ from $`\chi_i` by loops $`k_i` of unitary automorphisms of $`G`,
$`\chi_i t = \chi'_i t \circ k_i t`, and let $`\theta_i` be continuous lifts of the normalized
complex determinants $`\det_{\mathbb{C}} k_i / |\det_{\mathbb{C}} k_i|` through {name}`Circle.exp`,
so that $`\theta_i 1 - \theta_i 0` is $`2\pi` times the winding number of $`\det_{\mathbb{C}} k_i`.

* *The Conley–Zehnder indices.* Read in $`\chi'_i`, the index of $`\Phi_i` gains twice the Maslov
  index of the loop $`k_i^{-1}`, which is minus the winding number of $`\det_{\mathbb{C}} k_i^{-1}`:
  in the convention of {name}`TauCeti.SymplecticForm.conleyZehnderIndex`,
  $`2\pi \operatorname{CZ}^{\chi'}(\Phi_i) = 2\pi \operatorname{CZ}^{\chi}(\Phi_i) + 2 (\theta_i(1) - \theta_i(0))`
  ({name}`TauCeti.SmoothTwoForm.frameConleyZehnderIndex_mul_two_pi_eq_of_complex`).
* *The relative first Chern number.* The transition between the complex frames along the end
  $`s = i` is the loop $`k_i^{-1}`, so the change of trivialization law
  {name}`TauCeti.cylinderClutchingNumber_mul_two_pi_eq` gives
  $`2\pi c_1^{\chi'}(u) = 2\pi c_1^{\chi}(u) - (\theta_1(1) - \theta_1(0)) + (\theta_0(1) - \theta_0(0))`:
  the end $`s = 1` is oriented as the boundary of the cylinder and the end $`s = 0` against it.

So the changes $`2 (\theta_i 1 - \theta_i 0)` of the two indices are cancelled by twice the change
of the relative first Chern number. The relative sign of $`c_1^{\chi}` and
$`\operatorname{CZ}^{\chi}(\Phi_1)` in the frame-independent combination is fixed by these
conventions; it is the sign of the recapping law
$`\operatorname{CZ}(\Phi; \gamma, u') = \operatorname{CZ}(\Phi; \gamma, u) - 2 c_1(D' -_{v} D)`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Cap.ConleyZehnder")}`TauCeti.Floer.IsSmoothBasedCap.frameConleyZehnderIndex_eq_sub_two_mul_firstChernHom`),
of which this is the analogue for cylinders with frames prescribed at both ends.

*Pairs of pants.* A pair of pants with output $`\gamma_0` and inputs $`\gamma_1`, $`\gamma_2`
meeting at a point is a cylinder whose end $`s = 1` is the concatenation of the two inputs: cut open
along a seam from the output to the point where the inputs meet, it is a map $`u` of the square with
$`u(s, 1) = u(s, 0)`, whose end $`s = 1` is split by continuous maps $`a`, $`b` of the unit
interval, $`a(0) = 0`, $`a(1) = b(0)`, $`b(1) = 1`, into the inputs $`t \mapsto u(1, a(t))` and
$`t \mapsto u(1, b(t))`; the standard concatenation has $`a(t) = t / 2` and $`b(t) = (1 + t) / 2`. A
unitary frame $`\chi_1` along the end $`s = 1` that takes the same values at $`t = 0` and at
$`t = b(0)`, where the inputs meet, restricts to unitary frames along both inputs, and conversely
two unitary frames along the inputs with the same value at that point concatenate to one. The
relative first Chern number of the pair of pants relative to frames along its three boundary loops
is read on the cylinder covering it, relative to $`\chi_0` and $`\chi_1`, and the combination of the
Riemann–Roch formula for the pair of pants, whose term $`n \chi(S) = -n` does not involve the
frames,

$`2 c_1^{\chi}(u) + \operatorname{CZ}^{\chi}(\Phi_1) + \operatorname{CZ}^{\chi}(\Phi_2) - \operatorname{CZ}^{\chi}(\Phi_0)`,

with the inputs counted positively and the output negatively, does not depend on the frames
({forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`).
The proof is the one for the cylinder: the change of frame along the end $`s = 1` is a loop of
unitary automorphisms whose restrictions are the changes of frame along the two inputs, and the
winding of its determinant along $`s = 1` is the sum of the windings along the inputs. Relative to
the ends of a frame over the whole pair of pants the relative first Chern number vanishes
({forward}`TauCeti.SmoothTwoForm.cylinderClutchingNumber_complexFrame_eq_zero_of_continuous`), and
the invariant is
$`\operatorname{CZ}(\Phi_1) + \operatorname{CZ}(\Phi_2) - \operatorname{CZ}(\Phi_0)` read in that
frame
({forward (full := TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub)}`two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub`,
in the namespace {name}`TauCeti.SmoothTwoForm`). This is the comparison needed to pass from the
index of the linearized Floer operator along a pair of pants in a manifold, computed in a frame over
the pair of pants, to the Conley–Zehnder indices of its asymptotic orbits read in other frames, such
as frames extending over their caps.

## Main results

* {forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq`:
  $`2 c_1^{\chi}(u) + \operatorname{CZ}^{\chi}(\Phi_1) - \operatorname{CZ}^{\chi}(\Phi_0)` does not
  depend on the unitary frames $`\chi` along the ends of the cylinder.
* {forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub`:
  it is $`\operatorname{CZ}(\Phi_1) - \operatorname{CZ}(\Phi_0)` read in the ends of a frame over
  the whole cylinder.
* {forward}`TauCeti.SmoothTwoForm.cylinderClutchingNumber_complexFrame_eq_zero_of_continuous`: the
  relative first Chern number vanishes relative to the ends of a frame over the whole cylinder.
* {forward}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`:
  $`2 c_1^{\chi}(u) + \operatorname{CZ}^{\chi}(\Phi_1) + \operatorname{CZ}^{\chi}(\Phi_2) - \operatorname{CZ}^{\chi}(\Phi_0)`
  does not depend on the unitary frames $`\chi` along the output and the two inputs of a pair of
  pants.
* {forward (full := TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub)}`two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub`
  (in the namespace {name}`TauCeti.SmoothTwoForm`): it is
  $`\operatorname{CZ}(\Phi_1) + \operatorname{CZ}(\Phi_2) - \operatorname{CZ}(\Phi_0)` read in the
  ends of a frame over the whole pair of pants.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number by clutching) and Appendix C.3 (the dependence of
  the Conley–Zehnder index of an asymptotic operator on the trivialization).
* C. Wendl, _Lectures on Symplectic Field Theory_, arXiv:1612.01009 (the relative first Chern
  number $`c_1^{\tau}` and the Conley–Zehnder indices relative to asymptotic trivializations in the
  Riemann–Roch formula for punctured surfaces).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ E = 2 * finrank ℂ G)] {u : C(Fin 2 → unitInterval, M)}

/-- *The relative first Chern number under a change of unitary end frames.* For a map {lean}`u` of
the cylinder and periodic real frames $`\chi_i`, $`\chi'_i` of the tangent bundle along its ends
$`s = i`, complex linear for {lean}`J`, which differ by complex automorphisms $`k_i` of the model,
$`\chi_i t = \chi'_i t \circ k_i t`, and for continuous lifts $`\theta_i` of the normalized
determinants of $`k_i` through {name}`Circle.exp`, $`2\pi` times the relative first Chern number of
$`(TM, J)` relative to $`\chi'_0` and $`\chi'_1` is $`2\pi` times that relative to {lean}`χ₀` and
{lean}`χ₁`, minus {lean}`θ₁ 1 - θ₁ 0`, plus {lean}`θ₀ 1 - θ₀ 0`. -/
private theorem cylinderClutchingNumber_complexFrame_mul_two_pi_eq
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : Continuous fun q : unitInterval × G ↦ (⟨u ![0, q.1], χ₀ q.1 q.2⟩ : TangentBundle I M))
    (hχ₀' : Continuous fun q : unitInterval × G ↦
      (⟨u ![0, q.1], χ₀' q.1 q.2⟩ : TangentBundle I M))
    (hχ₁ : Continuous fun q : unitInterval × G ↦ (⟨u ![1, q.1], χ₁ q.1 q.2⟩ : TangentBundle I M))
    (hχ₁' : Continuous fun q : unitInterval × G ↦
      (⟨u ![1, q.1], χ₁' q.1 q.2⟩ : TangentBundle I M))
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J.toContMDiff 0 (u ![0, t]) (χ₀ t v))
    (hχ₀J' : ∀ t v, χ₀' t (Complex.I • v) = J.toContMDiff 0 (u ![0, t]) (χ₀' t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J.toContMDiff 0 (u ![1, t]) (χ₁ t v))
    (hχ₁J' : ∀ t v, χ₁' t (Complex.I • v) = J.toContMDiff 0 (u ![1, t]) (χ₁' t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₀p' : ∀ v, χ₀' 0 v = χ₀' 1 v)
    (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v) (hχ₁p' : ∀ v, χ₁' 0 v = χ₁' 1 v)
    {k₀ k₁ : unitInterval → G ≃L[ℂ] G} (hk₀ : ∀ t v, χ₀ t v = χ₀' t (k₀ t v))
    (hk₁ : ∀ t v, χ₁ t v = χ₁' t (k₁ t v)) {θ₀ θ₁ : unitInterval → ℝ} (hθ₀ : Continuous θ₀)
    (hθ₁ : Continuous θ₁) (hθ₀k : ∀ t, Circle.exp (θ₀ t) = (k₀ t).normalizedDet)
    (hθ₁k : ∀ t, Circle.exp (θ₁ t) = (k₁ t).normalizedDet) :
    (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) (hχ₀J' t))
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) (hχ₁J' t)) : ℝ) * (2 * Real.pi) =
      cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) (hχ₀J t))
          (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) (hχ₁J t)) * (2 * Real.pi) -
        (θ₁ 1 - θ₁ 0) + (θ₀ 1 - θ₀ 0) := by
  have hγ (i : unitInterval) : u ![i, 1] = u ![i, 0] := hu i
  -- Along each end the transition between the complex frames is the loop `k⁻¹`, whose normalized
  -- determinant `-θ` lifts.
  have hswept {γ : unitInterval → M} {χ χ' : ∀ t, G ≃L[ℝ] TangentSpace I (γ t)}
      (hχJ : ∀ t v, χ t (Complex.I • v) = J.toContMDiff 0 (γ t) (χ t v))
      (hχJ' : ∀ t v, χ' t (Complex.I • v) = J.toContMDiff 0 (γ t) (χ' t v))
      {k : unitInterval → G ≃L[ℂ] G}
      (hk : ∀ t v, χ t v = χ' t (k t v)) {θ : unitInterval → ℝ} (hθ : Continuous θ)
      (hθk : ∀ t, Circle.exp (θ t) = (k t).normalizedDet) :
      Circle.sweptAngle (fun t ↦ (((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
        ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm).normalizedDet) = -θ 1 - -θ 0 := by
    have hlift (t : unitInterval) : Circle.exp (-θ t) =
        (((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
          ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm).normalizedDet := by
      have htr : ((J.toContMDiff 0).complexFrame (χ' t) (hχJ' t)).trans
          ((J.toContMDiff 0).complexFrame (χ t) (hχJ t)).symm = (k t).symm :=
        (J.toContMDiff 0).complexFrame_trans_complexFrame_symm _ _ fun v ↦ by
          rw [hk, ContinuousLinearEquiv.apply_symm_apply]
      rw [htr, ContinuousLinearEquiv.normalizedDet_symm, Circle.exp_neg, hθk]
    exact Circle.sweptAngle_eq_sub
      ((Circle.exp.continuous.comp hθ.neg).congr hlift) hθ.neg hlift
  rw [cylinderClutchingNumber_mul_two_pi_eq hu
    ((J.toContMDiff 0).isLoopFrame_complexFrame (hγ 0) hχ₀ hχ₀J hχ₀p)
    ((J.toContMDiff 0).isLoopFrame_complexFrame (hγ 0) hχ₀' hχ₀J' hχ₀p')
    ((J.toContMDiff 0).isLoopFrame_complexFrame (hγ 1) hχ₁ hχ₁J hχ₁p)
    ((J.toContMDiff 0).isLoopFrame_complexFrame (hγ 1) hχ₁' hχ₁J' hχ₁p'),
    hswept hχ₀J hχ₀J' hk₀ hθ₀ hθ₀k, hswept hχ₁J hχ₁J' hk₁ hθ₁ hθ₁k]
  ring

/-- *Frame independence of
$`2 c_1^{\chi} + \operatorname{CZ}^{\chi}(\Phi_1) - \operatorname{CZ}^{\chi}(\Phi_0)` on a
cylinder.* Let {lean}`u` be a map of the cylinder, $`u(s, 1) = u(s, 0)`, and let {lean}`χ₀`,
$`\chi'_0` and {lean}`χ₁`, $`\chi'_1` be unitary frames of the tangent bundle along its ends
$`t \mapsto u (0, t)` and $`t \mapsto u (1, t)`: periodic symplectic frames carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` on the complex inner product space
{lean}`G` to {lean}`σ`, and complex linear for {lean}`J`. Let {lean}`Φ₀` and {lean}`Φ₁` be
continuous families of linear maps along the two ends preserving {lean}`σ`. Then twice the relative
first Chern number of $`(TM, J)` along {lean}`u` relative to the end frames, plus the Conley–Zehnder
index of {lean}`Φ₁` read in the frame along the end $`s = 1`, minus that of {lean}`Φ₀` read in the
frame along the end $`s = 0`, is the same for the frames $`\chi'` as for the frames $`\chi`. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₀J' : ∀ t v, χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₁J' : ∀ t v, χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₀p' : ∀ v, χ₀' 0 v = χ₀' 1 v)
    (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v) (hχ₁p' : ∀ v, χ₁' 0 v = χ₁' 1 v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, 0]) ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, 0]) ↦
      (⟨u ![1, q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) fun v ↦
          (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) fun v ↦
          (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁' hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ =
      2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁ hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ := by
  -- Along each end the two frames differ by a loop `k` of complex automorphisms of the model, and
  -- `θ` lifts its normalized determinant.
  obtain ⟨k₀, hk₀c, hk₀⟩ := J.exists_continuous_complex_frame_change hχ₀.continuous
    hχ₀'.continuous hχ₀J hχ₀J'
  obtain ⟨k₁, hk₁c, hk₁⟩ := J.exists_continuous_complex_frame_change hχ₁.continuous
    hχ₁'.continuous hχ₁J hχ₁J'
  obtain ⟨θ₀, hθ₀, hθ₀k, -⟩ := Circle.exists_sweptAngle_eq_sub hk₀c.normalizedDet
  obtain ⟨θ₁, hθ₁, hθ₁k, -⟩ := Circle.exists_sweptAngle_eq_sub hk₁c.normalizedDet
  -- The relative first Chern number changes by the windings at the two ends.
  have hc := cylinderClutchingNumber_complexFrame_mul_two_pi_eq hu hχ₀.continuous
    hχ₀'.continuous hχ₁.continuous hχ₁'.continuous
    (fun t v ↦ (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) hχ₀p hχ₀p' hχ₁p hχ₁p'
    hk₀ hk₁ hθ₀ hθ₁ hθ₀k hθ₁k
  -- Each index changes by twice the winding at its end.
  have hm₀ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hχ₀ hχ₀'
    (trans_symm_zero_eq_trans_symm_one hχ₀p hχ₀p') hk₀ hθ₀ hθ₀k hΦ₀ hΦ₀σ
  have hm₁ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hχ₁ hχ₁'
    (trans_symm_zero_eq_trans_symm_one hχ₁p hχ₁p') hk₁ hθ₁ hθ₁k hΦ₁ hΦ₁σ
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  linear_combination 2 * hc + hm₁ - hm₀

/-- *The relative first Chern number relative to the ends of a frame over the whole cylinder.* Let
{lean}`u` be a map of the cylinder and {lean}`ψ` a real frame of the tangent bundle along {lean}`u`
on the whole square, continuous into the tangent bundle, complex linear for {lean}`J` and periodic
on the loops of the cylinder, $`\psi (s, 1) = \psi (s, 0)`. Then the relative first Chern number of
$`(TM, J)` along {lean}`u` relative to the restrictions {lean}`χ₀` and {lean}`χ₁` of {lean}`ψ` to
the two ends vanishes. -/
theorem cylinderClutchingNumber_complexFrame_eq_zero_of_continuous
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])} {χ₁ : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (u y)}
    (hψ : Continuous fun q : (Fin 2 → unitInterval) × G ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M))
    (hψJ : ∀ y v, ψ y (Complex.I • v) = J (u y) (ψ y v))
    (hψp : ∀ s v, ψ ![s, 1] v = ψ ![s, 0] v)
    (hψ₀ : ∀ t v, ψ ![0, t] v = χ₀ t v) (hψ₁ : ∀ t v, ψ ![1, t] v = χ₁ t v) :
    cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
        (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
      (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
        (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) = 0 := by
  have hψJc (y : Fin 2 → unitInterval) (v : G) :=
    (hψJ y v).trans (J.toContMDiff_apply 0 _ _).symm
  refine cylinderClutchingNumber_eq_zero_of_continuous
    (Φ := fun y ↦ (J.toContMDiff 0).complexFrame (ψ y) (hψJc y))
    ((J.toContMDiff 0).continuous_complexFrame hψ hψJc) (fun s v ↦
      (J.toContMDiff 0).mk_complexFrame_eq_mk_complexFrame _ _
        (TotalSpace.ext (hu s) (heq_of_eq (hψp s v)))) (fun t ↦ ?_) fun t ↦ ?_
  · ext v
    simp only [(J.toContMDiff 0).complexFrame_apply, hψ₀]
  · ext v
    simp only [(J.toContMDiff 0).complexFrame_apply, hψ₁]

/-- *The invariant in a frame of the whole cylinder.* Let {lean}`u` be a map of the cylinder and
{lean}`ψ` a real frame of the tangent bundle along {lean}`u` on the whole square, continuous into
the tangent bundle, complex linear for {lean}`J` and periodic on the loops of the cylinder,
$`\psi (s, 1) = \psi (s, 0)`, whose restrictions $`\chi'_0` and $`\chi'_1` to the two ends are
symplectic frames carrying $`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to
{lean}`σ`. Then for all unitary frames {lean}`χ₀`, {lean}`χ₁` along the ends, twice the relative
first Chern number of $`(TM, J)` relative to them plus the index of {lean}`Φ₁` read in {lean}`χ₁`
minus the index of {lean}`Φ₀` read in {lean}`χ₀` is the index of {lean}`Φ₁` read in $`\chi'_1` minus
the index of {lean}`Φ₀` read in $`\chi'_0`: relative to the ends of a frame over the whole cylinder
the relative first Chern number vanishes. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq_sub
    (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v)
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (u y)}
    (hψ : Continuous fun q : (Fin 2 → unitInterval) × G ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M))
    (hψJ : ∀ y v, ψ y (Complex.I • v) = J (u y) (ψ y v))
    (hψp : ∀ s v, ψ ![s, 1] v = ψ ![s, 0] v)
    (hψ₀ : ∀ t v, ψ ![0, t] v = χ₀' t v) (hψ₁ : ∀ t v, ψ ![1, t] v = χ₁' t v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, 0]) ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, 0]) ↦
      (⟨u ![1, q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁ hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₁' hΦ₁ hΦ₁σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ := by
  -- The end frames of `ψ` are complex linear and periodic.
  have hχ₀J' (t : unitInterval) (v : G) : χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v) := by
    rw [← hψ₀, ← hψ₀, hψJ]
  have hχ₁J' (t : unitInterval) (v : G) : χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v) := by
    rw [← hψ₁, ← hψ₁, hψJ]
  have hend (i : unitInterval) {χ' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![i, t])}
      (h : ∀ t v, ψ ![i, t] v = χ' t v) (v : G) : χ' 0 v = χ' 1 v := by
    rw [← h, ← h, hψp]
  -- Relative to the ends of `ψ`, the relative first Chern number vanishes.
  rw [← two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_sub_eq hu hχ₀ hχ₀' hχ₁ hχ₁'
    hχ₀J hχ₀J' hχ₁J hχ₁J' hχ₀p (hend 0 hψ₀) hχ₁p (hend 1 hψ₁) hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ,
    cylinderClutchingNumber_complexFrame_eq_zero_of_continuous hu hχ₀J' hχ₁J' hψ hψJ hψp hψ₀ hψ₁,
    Int.cast_zero, mul_zero, zero_add]

/-! ### Pairs of pants -/

section PairOfPants

variable {a b : unitInterval → unitInterval}

/-- *Frame independence of
$`2 c_1^{\chi} + \operatorname{CZ}^{\chi}(\Phi_1) + \operatorname{CZ}^{\chi}(\Phi_2) - \operatorname{CZ}^{\chi}(\Phi_0)`
on a pair of pants.* Let {lean}`u` be a map of the cylinder, $`u(s, 1) = u(s, 0)`, and let
continuous maps {lean}`a`, {lean}`b` of the unit interval with {lean}`a 0 = 0`, {lean}`a 1 = b 0`
and {lean}`b 1 = 1` split its end $`s = 1` into the two loops $`t \mapsto u(1, a(t))` and
$`t \mapsto u(1, b(t))`, the inputs of a pair of pants with output the end $`t \mapsto u (0, t)`.
For $`a(t) = t / 2` and $`b(t) = (1 + t) / 2` this is a pair of pants cut open along a seam from its
output to the point where its two inputs meet. Let {lean}`χ₀`, $`\chi'_0` be unitary frames of the
tangent bundle along the output and {lean}`χ₁`, $`\chi'_1` unitary frames along the end $`s = 1`,
which take the same values at $`t = 0` and at $`t = b(0)`, so that they restrict to unitary frames
along the two inputs. Let {lean}`Φ₀`, {lean}`Φ₁` and {lean}`Φ₂` be continuous families of linear
maps along the output and the two inputs preserving {lean}`σ`. Then twice the relative first Chern
number of $`(TM, J)` along {lean}`u` relative to the frames, plus the Conley–Zehnder indices of
{lean}`Φ₁` and {lean}`Φ₂` read in the restrictions of the frame along $`s = 1`, minus the index of
{lean}`Φ₀`, is the same for the frames $`\chi'` as for the frames $`\chi`. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq
    (hu : ∀ s, u ![s, 1] = u ![s, 0]) (ha : Continuous a) (hb : Continuous b) (ha₀ : a 0 = 0)
    (hab : a 1 = b 0) (hb₁ : b 1 = 1)
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₀J' : ∀ t v, χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₁J' : ∀ t v, χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₀p' : ∀ v, χ₀' 0 v = χ₀' 1 v)
    (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v) (hχ₁p' : ∀ v, χ₁' 0 v = χ₁' 1 v)
    (hχ₁m : ∀ v, χ₁ 0 v = χ₁ (b 0) v) (hχ₁m' : ∀ v, χ₁' 0 v = χ₁' (b 0) v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, a 0]) ≃L[ℝ] TangentSpace I (u ![1, a t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, a 0]) ↦
      (⟨u ![1, a q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, a t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, a 0]) v w)
    {Φ₂ : ∀ t, TangentSpace I (u ![1, b 0]) ≃L[ℝ] TangentSpace I (u ![1, b t])}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (u ![1, b 0]) ↦
      (⟨u ![1, b q.1], Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t v w, σ.eval₂ (u ![1, b t]) (Φ₂ t v) (Φ₂ t w) = σ.eval₂ (u ![1, b 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀' t) fun v ↦
          (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁' t) fun v ↦
          (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁'.comp ha) hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁'.comp hb) hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ =
      2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁.comp ha) hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁.comp hb) hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ := by
  -- Along the output and along the end `s = 1` the two frames differ by loops `k` of complex
  -- automorphisms of the model, and `θ` lifts their normalized determinants.
  obtain ⟨k₀, hk₀c, hk₀⟩ := J.exists_continuous_complex_frame_change hχ₀.continuous
    hχ₀'.continuous hχ₀J hχ₀J'
  obtain ⟨k₁, hk₁c, hk₁⟩ := J.exists_continuous_complex_frame_change hχ₁.continuous
    hχ₁'.continuous hχ₁J hχ₁J'
  obtain ⟨θ₀, hθ₀, hθ₀k, -⟩ := Circle.exists_sweptAngle_eq_sub hk₀c.normalizedDet
  obtain ⟨θ₁, hθ₁, hθ₁k, -⟩ := Circle.exists_sweptAngle_eq_sub hk₁c.normalizedDet
  -- The relative first Chern number changes by the windings along the output and along `s = 1`.
  have hc := cylinderClutchingNumber_complexFrame_mul_two_pi_eq hu hχ₀.continuous
    hχ₀'.continuous hχ₁.continuous hχ₁'.continuous
    (fun t v ↦ (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₀J' t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm)
    (fun t v ↦ (hχ₁J' t v).trans (J.toContMDiff_apply 0 _ _).symm) hχ₀p hχ₀p' hχ₁p hχ₁p'
    hk₀ hk₁ hθ₀ hθ₁ hθ₀k hθ₁k
  -- The frames along `s = 1` restrict to periodic frames along the two inputs.
  have hfst {χ : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])} (hm : ∀ v, χ 0 v = χ (b 0) v) (v : G) :
      χ (a 0) v = χ (a 1) v := by
    rw [ha₀, hab]
    exact hm v
  have hsnd {χ : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])} (hp : ∀ v, χ 0 v = χ 1 v)
      (hm : ∀ v, χ 0 v = χ (b 0) v) (v : G) : χ (b 0) v = χ (b 1) v := by
    rw [hb₁, ← hp, hm]
  -- Each index changes by twice the winding along its loop, which for the inputs is the winding
  -- of the restriction of `k₁`, lifted by `θ₁ ∘ a` and `θ₁ ∘ b`.
  have hm₀ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex hχ₀ hχ₀'
    (trans_symm_zero_eq_trans_symm_one hχ₀p hχ₀p') hk₀ hθ₀ hθ₀k hΦ₀ hΦ₀σ
  have hm₁ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex (hχ₁.comp ha) (hχ₁'.comp ha)
    (trans_symm_zero_eq_trans_symm_one (χ := fun t ↦ χ₁ (a t)) (χ' := fun t ↦ χ₁' (a t))
      (hfst hχ₁m) (hfst hχ₁m')) (fun t ↦ hk₁ (a t))
    (hθ₁.comp ha) (fun t ↦ hθ₁k (a t)) hΦ₁ hΦ₁σ
  have hm₂ := frameConleyZehnderIndex_mul_two_pi_eq_of_complex (hχ₁.comp hb) (hχ₁'.comp hb)
    (trans_symm_zero_eq_trans_symm_one (χ := fun t ↦ χ₁ (b t)) (χ' := fun t ↦ χ₁' (b t))
      (hsnd hχ₁p hχ₁m) (hsnd hχ₁p' hχ₁m'))
    (fun t ↦ hk₁ (b t)) (hθ₁.comp hb) (fun t ↦ hθ₁k (b t)) hΦ₂ hΦ₂σ
  -- The winding along `s = 1` is the sum of the windings along the two inputs.
  have hθ : θ₁ 1 - θ₁ 0 = (θ₁ (a 1) - θ₁ (a 0)) + (θ₁ (b 1) - θ₁ (b 0)) := by
    rw [ha₀, hab, hb₁]
    ring
  refine mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
  simp only [Function.comp_apply] at hm₁ hm₂
  linear_combination 2 * hc + hm₁ + hm₂ - hm₀ - 2 * hθ

/-- *The invariant in a frame of the whole pair of pants.* Let {lean}`u` be a map of the cylinder
whose end $`s = 1` is split by {lean}`a` and {lean}`b` into the two inputs of a pair of pants, as in
{name}`TauCeti.SmoothTwoForm.two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq`,
and let {lean}`ψ` be a real frame of the tangent bundle along {lean}`u` on the whole square,
continuous into the tangent bundle, complex linear for {lean}`J`, periodic on the loops of the
cylinder, $`\psi (s, 1) = \psi (s, 0)`, and taking the same values at the points $`(1, 0)` and
{lean}`(1, b 0)` where the two inputs meet, so that it is a frame over the whole pair of pants.
Suppose its restrictions $`\chi'_0` and $`\chi'_1` to the two ends are symplectic frames carrying
$`\operatorname{Im} \langle \cdot, \cdot \rangle_{\mathbb{C}}` to {lean}`σ`. Then for all unitary
frames {lean}`χ₀` along the output and {lean}`χ₁` along the end $`s = 1` taking the same values at
$`t = 0` and at $`t = b(0)`, twice the relative first Chern number of $`(TM, J)` relative to them
plus the indices of {lean}`Φ₁` and {lean}`Φ₂` read in the restrictions of {lean}`χ₁` minus the index
of {lean}`Φ₀` read in {lean}`χ₀` is the sum of the indices of {lean}`Φ₁` and {lean}`Φ₂` read in the
restrictions of $`\chi'_1` minus the index of {lean}`Φ₀` read in $`\chi'_0`: relative to the ends of
a frame over the whole pair of pants the relative first Chern number vanishes. -/
theorem two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq_add_sub
    (hu : ∀ s, u ![s, 1] = u ![s, 0]) (ha : Continuous a) (hb : Continuous b) (ha₀ : a 0 = 0)
    (hab : a 1 = b 0) (hb₁ : b 1 = 1)
    {χ₀ χ₀' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![0, t])}
    {χ₁ χ₁' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![1, t])}
    (hχ₀ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀)
    (hχ₀' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![0, t]) χ₀')
    (hχ₁ : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁)
    (hχ₁' : IsSymplecticFrame σ (imInnerSymplecticForm G) (fun t ↦ u ![1, t]) χ₁')
    (hχ₀J : ∀ t v, χ₀ t (Complex.I • v) = J (u ![0, t]) (χ₀ t v))
    (hχ₁J : ∀ t v, χ₁ t (Complex.I • v) = J (u ![1, t]) (χ₁ t v))
    (hχ₀p : ∀ v, χ₀ 0 v = χ₀ 1 v) (hχ₁p : ∀ v, χ₁ 0 v = χ₁ 1 v)
    (hχ₁m : ∀ v, χ₁ 0 v = χ₁ (b 0) v)
    {ψ : ∀ y, G ≃L[ℝ] TangentSpace I (u y)}
    (hψ : Continuous fun q : (Fin 2 → unitInterval) × G ↦ (⟨u q.1, ψ q.1 q.2⟩ : TangentBundle I M))
    (hψJ : ∀ y v, ψ y (Complex.I • v) = J (u y) (ψ y v))
    (hψp : ∀ s v, ψ ![s, 1] v = ψ ![s, 0] v) (hψm : ∀ v, ψ ![1, 0] v = ψ ![1, b 0] v)
    (hψ₀ : ∀ t v, ψ ![0, t] v = χ₀' t v) (hψ₁ : ∀ t v, ψ ![1, t] v = χ₁' t v)
    {Φ₀ : ∀ t, TangentSpace I (u ![0, 0]) ≃L[ℝ] TangentSpace I (u ![0, t])}
    (hΦ₀ : Continuous fun q : unitInterval × TangentSpace I (u ![0, 0]) ↦
      (⟨u ![0, q.1], Φ₀ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₀σ : ∀ t v w, σ.eval₂ (u ![0, t]) (Φ₀ t v) (Φ₀ t w) = σ.eval₂ (u ![0, 0]) v w)
    {Φ₁ : ∀ t, TangentSpace I (u ![1, a 0]) ≃L[ℝ] TangentSpace I (u ![1, a t])}
    (hΦ₁ : Continuous fun q : unitInterval × TangentSpace I (u ![1, a 0]) ↦
      (⟨u ![1, a q.1], Φ₁ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₁σ : ∀ t v w, σ.eval₂ (u ![1, a t]) (Φ₁ t v) (Φ₁ t w) = σ.eval₂ (u ![1, a 0]) v w)
    {Φ₂ : ∀ t, TangentSpace I (u ![1, b 0]) ≃L[ℝ] TangentSpace I (u ![1, b t])}
    (hΦ₂ : Continuous fun q : unitInterval × TangentSpace I (u ![1, b 0]) ↦
      (⟨u ![1, b q.1], Φ₂ q.1 q.2⟩ : TangentBundle I M))
    (hΦ₂σ : ∀ t v w, σ.eval₂ (u ![1, b t]) (Φ₂ t v) (Φ₂ t w) = σ.eval₂ (u ![1, b 0]) v w) :
    2 * (cylinderClutchingNumber u (fun t ↦ (J.toContMDiff 0).complexFrame (χ₀ t) fun v ↦
          (hχ₀J t v).trans (J.toContMDiff_apply 0 _ _).symm)
        (fun t ↦ (J.toContMDiff 0).complexFrame (χ₁ t) fun v ↦
          (hχ₁J t v).trans (J.toContMDiff_apply 0 _ _).symm) : ℝ) +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁.comp ha) hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁.comp hb) hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀ hΦ₀ hΦ₀σ =
      frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁'.comp ha) hΦ₁ hΦ₁σ +
        frameConleyZehnderIndex (imInnerSymplecticForm G) (hχ₁'.comp hb) hΦ₂ hΦ₂σ -
        frameConleyZehnderIndex (imInnerSymplecticForm G) hχ₀' hΦ₀ hΦ₀σ := by
  -- The end frames of `ψ` are complex linear, periodic, and agree where the inputs meet.
  have hχ₀J' (t : unitInterval) (v : G) : χ₀' t (Complex.I • v) = J (u ![0, t]) (χ₀' t v) := by
    rw [← hψ₀, ← hψ₀, hψJ]
  have hχ₁J' (t : unitInterval) (v : G) : χ₁' t (Complex.I • v) = J (u ![1, t]) (χ₁' t v) := by
    rw [← hψ₁, ← hψ₁, hψJ]
  have hend (i : unitInterval) {χ' : ∀ t, G ≃L[ℝ] TangentSpace I (u ![i, t])}
      (h : ∀ t v, ψ ![i, t] v = χ' t v) (v : G) : χ' 0 v = χ' 1 v := by
    rw [← h, ← h, hψp]
  have hχ₁m' (v : G) : χ₁' 0 v = χ₁' (b 0) v := by
    rw [← hψ₁, ← hψ₁, hψm]
  -- Relative to the ends of `ψ`, the relative first Chern number vanishes.
  rw [← two_mul_cylinderClutchingNumber_add_frameConleyZehnderIndex_add_sub_eq hu ha hb ha₀ hab hb₁
    hχ₀ hχ₀' hχ₁ hχ₁' hχ₀J hχ₀J' hχ₁J hχ₁J' hχ₀p (hend 0 hψ₀) hχ₁p (hend 1 hψ₁) hχ₁m hχ₁m'
    hΦ₀ hΦ₀σ hΦ₁ hΦ₁σ hΦ₂ hΦ₂σ,
    cylinderClutchingNumber_complexFrame_eq_zero_of_continuous hu hχ₀J' hχ₁J' hψ hψJ hψp hψ₀ hψ₁,
    Int.cast_zero, mul_zero, zero_add]

end PairOfPants

end TauCeti.SmoothTwoForm
