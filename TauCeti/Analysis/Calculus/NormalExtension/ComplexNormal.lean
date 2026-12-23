/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousLinearMap
public import TauCeti.Analysis.Calculus.NormalExtension.Chart
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts adapted to a pseudoholomorphic curve

Let $`u : V \to W` be a curve in a normed space $`W` carrying a field $`J` of endomorphisms with
$`J^2 = -1` along $`u`, and let $`u` be $`J`-holomorphic for a fixed structure $`j` on $`V`:
$`Du(j(v)) = J(u(a))(Du(v))`. Unlike a totally real submanifold, the image of $`u` is invariant
under $`J`, so the adapted extension of {name}`TauCeti.adaptedNormalExtension` degenerates along it
({name (scope := "TauCeti.Analysis.Calculus.AdaptedChart")}`TauCeti.not_isInvertible_fderiv_adaptedNormalExtension_complexLine`,
in {module -checked}`TauCeti.Analysis.Calculus.AdaptedChart`). Instead, choose a _complex normal
frame_ $`Z a : N \to L W`, for a real model $`N` of the normal directions, such that $`Du(a)`,
$`Z(a)` and $`J(u(a)) \circ Z(a)` together span $`W` freely. The *complex normal extension*

$`\Phi(a, x, y) = u(a) + Z(a)(x) + J(u(a))(Z(a)(y))` ({forward}`TauCeti.complexNormalExtension`)

is the normal extension of $`u` by the doubled frame $`(Z, J Z)`. On the zero section its derivative
is $`(v, x, y) \mapsto Du(v) + Z(x) + J(Z(y))`, which intertwines the standard structure
$`(v, x, y) \mapsto (j v, -y, x)` with $`J`
({forward}`TauCeti.fderiv_complexNormalExtension_intertwines`). So when this derivative is
invertible, $`\Phi` is a local diffeomorphism ({forward}`TauCeti.exists_complexNormalChart`) which
straightens the curve to the zero section $`V \times \{0\}` and pulls $`J` back to the standard
structure along it ({forward}`OpenPartialHomeomorph.pullbackEnd_of_coe_eq_complexNormalExtension`).
These are the local coordinates of McDuff–Salamon Lemma 2.4.2.

*Transverse control.* The chart is only as regular as $`u`, $`Z` and $`J \circ u`: for $`C^1` data
it is a $`C^1` chart, and the pulled-back structure
$`\Phi^* J = D\Phi^{-1} \circ (J \circ \Phi) \circ D\Phi` is in general only continuous. It is
nevertheless Lipschitz in the normal directions: near the base point,

$`\|\Phi^* J(a, w) - \Phi^* J(a, 0)\| \le C \|w\|`

({name}`OpenPartialHomeomorph.exists_norm_pullbackEnd_sub_pullbackEnd_le_of_coe_eq_normalExtension`,
in {module}`TauCeti.Analysis.Calculus.NormalExtension.Chart`). This holds for any chart given by a
normal extension $`\gamma x + A x w` with $`C^1` data and a field $`J` that is Lipschitz near the
base point, because such a chart is affine in the normal variable:
$`\Phi (a, w) - \Phi (a, 0) = A a w`, and $`D\Phi(a, w) - D\Phi(a, 0)` is
$`(v, w') \mapsto (DA(v))(w)`, both linear in $`w`. No derivative of $`\Phi^* J` in the curve
direction enters. For the complex normal chart it gives $`\|\Phi^* J(a, w) - J_{std}\| \le C \|w\|`
({forward}`OpenPartialHomeomorph.exists_norm_pullbackEnd_sub_le_of_coe_eq_complexNormalExtension`).
This is the coefficient bound behind the estimate
$`|\partial_s b + J_{std} \partial_t b| \le C |b| |d(a, b)|` for the normal component $`b` of a
second $`\Phi^* J`-holomorphic curve $`(a, b)`, through which unique continuation compares two
holomorphic curves; that estimate itself is not stated here.

## Main declarations

* {forward}`TauCeti.complexNormalExtension`: the extension $`u(a) + Z(a)(x) + J(u(a))(Z(a)(y))`.
* {forward}`TauCeti.fderiv_complexNormalExtension_zero`: its derivative on the zero section.
* {forward}`TauCeti.fderiv_complexNormalExtension_intertwines`: that derivative is complex linear.
* {forward}`TauCeti.exists_complexNormalChart`: the inverse function theorem for the extension, a
  case of {name}`TauCeti.exists_normalExtensionChart`.
* {forward}`OpenPartialHomeomorph.pullbackEnd_of_coe_eq_complexNormalExtension`: the pulled-back
  structure is standard on the zero section.
* {forward}`OpenPartialHomeomorph.exists_norm_pullbackEnd_sub_le_of_coe_eq_complexNormalExtension`:
  the pulled-back structure differs from the standard one by $`O(\|w\|)`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Lemma 2.4.2 and its proof (coordinates along an embedded holomorphic disc).
-/

public noncomputable section

open Set Filter
open scoped Topology ContDiff NNReal

namespace TauCeti

section Extension

variable {𝕜 V N W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {u : V → W} {J : W → W →L[𝕜] W} {Z : V → N →L[𝕜] W}

/-- The *complex normal extension* $`(a, x, y) \mapsto u(a) + Z(a)(x) + J(u(a))(Z(a)(y))` of a curve
{lean}`u` by a frame {lean}`Z` of normal directions and its image $`J Z`. -/
def complexNormalExtension (u : V → W) (J : W → W →L[𝕜] W) (Z : V → N →L[𝕜] W) :
    V × (N × N) → W :=
  normalExtension u fun a ↦ (Z a).coprod ((J (u a)).comp (Z a))

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- Express the complex normal extension through its doubled normal frame. -/
theorem complexNormalExtension_eq_normalExtension (u : V → W) (J : W → W →L[𝕜] W)
    (Z : V → N →L[𝕜] W) :
    complexNormalExtension u J Z =
      normalExtension u fun a ↦ (Z a).coprod ((J (u a)).comp (Z a)) := by
  rfl

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- Evaluate a complex normal extension. -/
@[simp]
theorem complexNormalExtension_apply (p : V × (N × N)) :
    complexNormalExtension u J Z p = u p.1 + Z p.1 p.2.1 + J (u p.1) (Z p.1 p.2.2) := by
  simp [complexNormalExtension_eq_normalExtension, ContinuousLinearMap.coprod_apply, add_assoc]

omit [NormedAddCommGroup V] [NormedSpace 𝕜 V] in
/-- The complex normal extension agrees with the curve on the zero section. -/
theorem complexNormalExtension_zero (a : V) : complexNormalExtension u J Z (a, 0) = u a := by
  simp

/-- The complex normal extension has the common regularity of the curve, the frame and {lean}`J`. -/
theorem contDiffAt_complexNormalExtension {n : ℕ∞ω} {a : V} {y : N × N}
    (hu : ContDiffAt 𝕜 n u a) (hZ : ContDiffAt 𝕜 n Z a) (hJ : ContDiffAt 𝕜 n J (u a)) :
    ContDiffAt 𝕜 n (complexNormalExtension u J Z) (a, y) := by
  rw [complexNormalExtension_eq_normalExtension]
  exact contDiffAt_normalExtension hu (hZ.continuousLinearMapCoprod ((hJ.comp a hu).clm_comp hZ))

/-- If {lean}`u` and {lean}`Z` are $`C^n` on a set {lean}`U` and {lean}`u` maps {lean}`U` into a set
{lean}`Ω` on which {lean}`J` is $`C^n`, the complex normal extension is $`C^n` on {lean}`U ×ˢ univ`.
-/
theorem contDiffOn_complexNormalExtension {n : ℕ∞ω} {U : Set V} {Ω : Set W}
    (hu : ContDiffOn 𝕜 n u U) (hZ : ContDiffOn 𝕜 n Z U) (hJ : ContDiffOn 𝕜 n J Ω)
    (huΩ : MapsTo u U Ω) :
    ContDiffOn 𝕜 n (complexNormalExtension u J Z) (U ×ˢ univ) := by
  rw [complexNormalExtension_eq_normalExtension]
  exact contDiffOn_normalExtension hu
    (hZ.continuousLinearMapCoprod ((hJ.comp hu huΩ).clm_comp hZ))

/-- On the zero section the derivative of the complex normal extension is the frame
$`(v, x, y) \mapsto Du(v) + Z(x) + J(Z(y))`. It needs only a continuous frame and a continuous
{lean}`J`. -/
theorem hasFDerivAt_complexNormalExtension_zero {a : V} {D : V →L[𝕜] W}
    (hu : HasFDerivAt u D a) (hZ : ContinuousAt Z a) (hJ : ContinuousAt J (u a)) :
    HasFDerivAt (complexNormalExtension u J Z)
      (D.coprod ((Z a).coprod ((J (u a)).comp (Z a)))) (a, 0) := by
  rw [complexNormalExtension_eq_normalExtension]
  exact hasFDerivAt_normalExtension_zero hu
    (hZ.continuousLinearMapCoprod ((hJ.comp hu.continuousAt).clm_comp hZ))

/-- The derivative of the complex normal extension on the zero section. -/
theorem fderiv_complexNormalExtension_zero {a : V} (hu : DifferentiableAt 𝕜 u a)
    (hZ : ContinuousAt Z a) (hJ : ContinuousAt J (u a)) :
    fderiv 𝕜 (complexNormalExtension u J Z) (a, 0) =
      (fderiv 𝕜 u a).coprod ((Z a).coprod ((J (u a)).comp (Z a))) :=
  (hasFDerivAt_complexNormalExtension_zero hu.hasFDerivAt hZ hJ).fderiv

/-- *The first jet is complex linear.* If {lean}`u` is {lean}`J`-holomorphic at {lean}`a` for the
structure {lean}`j` on {lean}`V` and $`J (u a)^2 = -1`, the derivative of the complex normal
extension at $`(a, 0)` carries the standard structure $`(v, x, y) \mapsto (j v, -y, x)` to
{lean}`J (u a)`. -/
theorem fderiv_complexNormalExtension_intertwines {j : V →L[𝕜] V} {a : V}
    (hu : DifferentiableAt 𝕜 u a) (hZ : ContinuousAt Z a) (hJ : ContinuousAt J (u a))
    (hhol : ∀ v, fderiv 𝕜 u a (j v) = J (u a) (fderiv 𝕜 u a v))
    (hsq : ∀ w, J (u a) (J (u a) w) = -w) (v : V) (x y : N) :
    fderiv 𝕜 (complexNormalExtension u J Z) (a, 0) (j v, (-y, x)) =
      J (u a) (fderiv 𝕜 (complexNormalExtension u J Z) (a, 0) (v, (x, y))) := by
  rw [fderiv_complexNormalExtension_zero hu hZ hJ]
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, map_neg, map_add,
    hhol, hsq]
  abel

/-- *The flat complex slice.* For the slice $`V \times \{0\}` of $`V \times (N \times N)` with the
standard structure and the frame $`x \mapsto (0, (x, 0))`, the complex normal extension is the
identity. -/
@[simp]
theorem complexNormalExtension_inl (j : V →L[𝕜] V) :
    complexNormalExtension (ContinuousLinearMap.inl 𝕜 V (N × N))
      (fun _ ↦ j.prodMap ((-ContinuousLinearMap.snd 𝕜 N N).prod (ContinuousLinearMap.fst 𝕜 N N)))
      (fun _ ↦ (ContinuousLinearMap.inr 𝕜 V (N × N)).comp (ContinuousLinearMap.inl 𝕜 N N)) =
      id := by
  funext p
  ext <;> simp

end Extension

section Chart

variable {𝕜 V N W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {u : V → W} {J : W → W →L[𝕜] W} {Z : V → N →L[𝕜] W}

/-- *Complex normal charts exist.* Let {lean}`u` and the frame {lean}`Z` be $`C^{\mathcal{l}}` on an
open {lean}`U`, and {lean}`J` be $`C^{\mathcal{l}}` on an open {lean}`Ω` containing $`u(U)`, with
$`1 \le \mathcal{l}`. If at $`a_0 \in U` the frame $`(v, x, y) \mapsto Du(v) + Z(x) + J(Z(y))` is
invertible, the complex normal extension restricts to a partial homeomorphism around $`(a_0, 0)`
with source in $`U \times N \times N`, target in {lean}`Ω`, and which is $`C^{\mathcal{l}}` with
$`C^{\mathcal{l}}` inverse. -/
theorem exists_complexNormalChart [CompleteSpace V] [CompleteSpace N] {U : Set V} {Ω : Set W}
    {a₀ : V} {ℓ : ℕ∞ω} (hU : IsOpen U) (hΩ : IsOpen Ω) (ha₀ : a₀ ∈ U) (hℓ : 1 ≤ ℓ)
    (hu : ContDiffOn 𝕜 ℓ u U) (hZ : ContDiffOn 𝕜 ℓ Z U) (hJ : ContDiffOn 𝕜 ℓ J Ω)
    (huΩ : MapsTo u U Ω)
    (hframe : ((fderiv 𝕜 u a₀).coprod ((Z a₀).coprod ((J (u a₀)).comp (Z a₀)))).IsInvertible) :
    ∃ e : OpenPartialHomeomorph (V × (N × N)) W, ⇑e = complexNormalExtension u J Z ∧
      (a₀, 0) ∈ e.source ∧ e.source ⊆ U ×ˢ univ ∧ e.target ⊆ Ω ∧
      ContDiffOn 𝕜 ℓ e e.source ∧ ContDiffOn 𝕜 ℓ e.symm e.target := by
  rw [complexNormalExtension_eq_normalExtension]
  exact exists_normalExtensionChart hU hΩ ha₀ hℓ hu
    (hZ.continuousLinearMapCoprod ((hJ.comp hu huΩ).clm_comp hZ)) huΩ hframe

end Chart

end TauCeti

namespace OpenPartialHomeomorph

section ComplexNormal

variable {𝕜 V N W : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {u : V → W} {J : W → W →L[𝕜] W} {Z : V → N →L[𝕜] W}
  {e : OpenPartialHomeomorph (V × (N × N)) W}

/-- *The chart straightens {lean}`J` along the curve.* At a point $`(a, 0)` of the source where
{lean}`u` is {lean}`J`-holomorphic for {lean}`j`, $`J (u a)^2 = -1` and the inverse chart is
differentiable, the pulled-back structure is the standard structure
$`(v, x, y) \mapsto (j v, -y, x)`. -/
theorem pullbackEnd_of_coe_eq_complexNormalExtension {j : V →L[𝕜] V}
    (he : ⇑e = TauCeti.complexNormalExtension u J Z) {a : V} (ha : (a, 0) ∈ e.source)
    (hu : DifferentiableAt 𝕜 u a) (hZ : ContinuousAt Z a) (hJ : ContinuousAt J (u a))
    (hhol : ∀ v, fderiv 𝕜 u a (j v) = J (u a) (fderiv 𝕜 u a v))
    (hsq : ∀ w, J (u a) (J (u a) w) = -w) (hs : DifferentiableAt 𝕜 e.symm (u a)) :
    e.pullbackEnd J (a, 0) =
      j.prodMap ((-ContinuousLinearMap.snd 𝕜 N N).prod (ContinuousLinearMap.fst 𝕜 N N)) := by
  have hea : e (a, 0) = u a := by rw [he, TauCeti.complexNormalExtension_zero]
  have hd : DifferentiableAt 𝕜 e (a, 0) := by
    rw [he]
    exact (TauCeti.hasFDerivAt_complexNormalExtension_zero hu.hasFDerivAt hZ hJ).differentiableAt
  refine ContinuousLinearMap.ext fun ⟨v, x, y⟩ ↦ ?_
  have hint := TauCeti.fderiv_complexNormalExtension_intertwines hu hZ hJ hhol hsq v x y
  rw [← he] at hint
  rw [pullbackEnd_apply, hea, ← hint, ← hea,
    e.fderiv_symm_apply_fderiv_apply_of_mem_source ha hd (by rwa [hea])]
  simp

end ComplexNormal

section ComplexNormalLipschitz

variable {𝕜 V N W : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {u : V → W} {J : W → W →L[𝕜] W} {Z : V → N →L[𝕜] W}
  {e : OpenPartialHomeomorph (V × (N × N)) W}

/-- *McDuff–Salamon Lemma 2.4.2: transverse control in a complex normal chart.* Let {lean}`u` be
{lean}`J`-holomorphic for {lean}`j` near {lean}`a₀`, with $`J^2 = -1` along {lean}`u` near
{lean}`a₀`, and let {lean}`e` be a chart whose underlying map is the complex normal extension, with
{lean}`u` and the frame {lean}`Z` of class $`C^1` at {lean}`a₀`, {lean}`J` of class $`C^1` at
{lean}`u a₀` and a $`C^1` inverse at {lean}`u a₀`. Then near $`(a_0, 0)` the pulled-back structure
differs from the standard structure $`(v, x, y) \mapsto (j v, -y, x)` by at most a constant times
the size of the normal coordinate. -/
theorem exists_norm_pullbackEnd_sub_le_of_coe_eq_complexNormalExtension {j : V →L[𝕜] V}
    (he : ⇑e = TauCeti.complexNormalExtension u J Z) {a₀ : V} (ha₀ : (a₀, 0) ∈ e.source)
    (hu : ContDiffAt 𝕜 1 u a₀) (hZ : ContDiffAt 𝕜 1 Z a₀) (hJ : ContDiffAt 𝕜 1 J (u a₀))
    (hes : ContDiffAt 𝕜 1 e.symm (u a₀))
    (hhol : ∀ᶠ a in 𝓝 a₀, ∀ v, fderiv 𝕜 u a (j v) = J (u a) (fderiv 𝕜 u a v))
    (hsq : ∀ᶠ a in 𝓝 a₀, ∀ w, J (u a) (J (u a) w) = -w) :
    ∃ C, ∀ᶠ p in 𝓝 (a₀, (0 : N × N)),
      ‖e.pullbackEnd J p -
        j.prodMap ((-ContinuousLinearMap.snd 𝕜 N N).prod (ContinuousLinearMap.fst 𝕜 N N))‖ ≤
        C * ‖p.2‖ := by
  have hA : ContDiffAt 𝕜 1 (fun a ↦ (Z a).coprod ((J (u a)).comp (Z a))) a₀ :=
    hZ.continuousLinearMapCoprod ((hJ.comp a₀ hu).clm_comp hZ)
  obtain ⟨K, t, ht, hK⟩ := hJ.exists_lipschitzOnWith
  obtain ⟨C, hC⟩ :=
    exists_norm_pullbackEnd_sub_pullbackEnd_le_of_coe_eq_normalExtension
      (he.trans (TauCeti.complexNormalExtension_eq_normalExtension u J Z)) ha₀ hu hA ht hK hes
  refine ⟨C, ?_⟩
  -- Near `a₀`, the structure is standard at the foot `(a, 0)` of each point `(a, w)`.
  have hJu : ∀ᶠ a in 𝓝 a₀, ContinuousAt J (u a) :=
    hu.continuousAt.eventually ((hJ.eventually (by simp)).mono fun _ h ↦ h.continuousAt)
  have hsymm : ∀ᶠ a in 𝓝 a₀, DifferentiableAt 𝕜 e.symm (u a) :=
    hu.continuousAt.eventually
      ((hes.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero)
  have hsrc : ∀ᶠ a in 𝓝 a₀, (a, (0 : N × N)) ∈ e.source :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds ha₀)
  have hfoot : ∀ᶠ a in 𝓝 a₀, e.pullbackEnd J (a, 0) =
      j.prodMap ((-ContinuousLinearMap.snd 𝕜 N N).prod (ContinuousLinearMap.fst 𝕜 N N)) := by
    filter_upwards [hsrc, hu.eventually (by simp), hZ.eventually (by simp), hJu, hhol, hsq,
      hsymm] with a h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact pullbackEnd_of_coe_eq_complexNormalExtension he h₁ (h₂.differentiableAt one_ne_zero)
      h₃.continuousAt h₄ h₅ h₆ h₇
  filter_upwards [hC, continuousAt_fst.eventually hfoot] with p hp hp'
  rwa [← hp']

end ComplexNormalLipschitz

end OpenPartialHomeomorph
