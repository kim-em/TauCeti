/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Complex
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.Antiperiodic
public import TauCeti.Analysis.Sobolev.Circle.LinearODE.ComplexOrientation
public import TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.PeriodicSobolev
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant signs of the orbit-torus operators periodic along the circle factor

Let $`\gamma` be a closed orbit of the suspension flow of a surface diffeomorphism and
$`C = S^1 \times \gamma` its orbit torus in $`S^1 \times Y_{\varphi}`. In a unitary trivialization
of the normal bundle, the normal operator of $`C` is $`D = \partial s + A`,
$`A \zeta = J_0 (\zeta' - S \zeta)`, for a loop $`S` which is infinitesimally symplectic for
$`\operatorname{Im} \langle \cdot, \cdot \rangle`, with return map $`P = \Psi(T)` of
$`\zeta' = S \zeta`. In Taubes's weighted count, each of the four real sign characters of the torus
twists $`D`, and the twisted operator contributes the sign of its determinant line: the orientation
obtained by transporting the complex orientation of a complex-linear reference operator, such as
$`\partial s + J_0 \partial t`, along a path of Fredholm operators to $`D`, read against the
orientation given by invertibility of $`D`. The two characters nontrivial along the circle factor
contribute $`+`
({module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.AntiperiodicOrientation`).
This file proves that the character trivial on both factors contributes
$`\operatorname{sgn} \det (1 - P)` and the character nontrivial on $`\gamma` only contributes
$`\operatorname{sgn} \det (1 + P)`.

For the characters trivial along the circle factor, $`D` acts on maps periodic in $`s`
({name}`TauCeti.periodicTorusOperator`). Unlike the operators antiperiodic in $`s`, it is not
invertible along a path to the complex-linear reference: $`\partial s + J_0 \partial t` has the
constant maps as kernel. It is the direct sum $`(J_0 L_S) \oplus B` of the asymptotic operator on
the $`s`-independent mode and an invertible operator $`B` on the other modes, and so are the
operators on all the finite covers of the torus
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SkewCover")}`TauCeti.skewTorusOperator`).
The determinant line of $`(J_0 L_S) \oplus B` is identified with that of the endomorphism $`1 - P`
of the fibre ({name}`TauCeti.detLineProdMapLoopOperatorEquiv`), through the identification for the
loop operator $`L_S \zeta = \zeta' - S \zeta`
({name}`TauCeti.CircleSobolev.detLineLoopOperatorEquiv`) and the inclusions of the $`s`-independent
mode. This file works with these direct sums, for paths of loops $`M \tau` and of invertible
operators $`B \tau`. The steps are:

* *Coherence.* Along a family, the normalized generators of the determinant lines of $`1 - P`
  ({name}`LinearMap.detLineEndGenerator`), transported to the operators
  $`(J_0 L_{M \tau}) \oplus B \tau`, form a continuous orientation of their determinant line bundle
  ({forward}`TauCeti.isDetLineCoherentOn_detLineProdMapLoopOperatorEquiv_symm`). A kernel chart
  $`(D_2, q)` of $`L_S` gives the kernel chart
  $`(l \mapsto (J_0 D_2 l, 0), ((a, y), l) \mapsto q (a, l))` of $`(J_0 L_S) \oplus B`, which reads
  the transported generators exactly as the first reads those of $`L_S`, whose coherence is
  {name}`TauCeti.CircleSobolev.isDetLineCoherentOn_detLineLoopOperatorEquiv_symm`. So transport
  along a path carries the transported generator at one end to the one at the other
  ({forward}`TauCeti.detLineOrientationTransport_rayOfNeZero_detLineProdMapLoopOperatorEquiv_symm`).
* *The complex orientation.* For a loop of complex-linear maps, the transported generator is complex
  positive
  ({forward}`TauCeti.isComplexPositiveDetLine_detLineCongrOfEq_detLineProdMapLoopOperatorEquiv_symm`),
  since $`1 - P` is complex linear and the identifications of kernels and cokernels commute with
  $`I`. Hence transporting the complex orientation from a complex-linear loop gives the transported
  generator ({forward}`TauCeti.detLineOrientationTransport_rayOfNeZero_prodMap_loopOperator`).
* *The sign.* At a bijective endpoint the transported generator is $`\det (1 - P)` times the
  generator of the trivialization given by bijectivity
  ({name}`LinearMap.detLineCongrKerCoker_symm_detLineEndGenerator_eq_det_smul`), so the determinant
  sign is $`\operatorname{sgn} \det (1 - P)`
  ({forward}`TauCeti.sign_detLineEquivOfBijective_prodMap_loopOperator_eq_sign_det`). For the
  operators on maps periodic in $`s` this is
  {forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det`. The character
  nontrivial on $`\gamma` only is realized in the periodic gauge by the loop $`S_a` of
  {name}`TauCeti.CircleSobolev.antiperiodicGaugeLoop`, whose return map is $`-P`; its sign is
  $`\operatorname{sgn} \det (1 + P)`
  ({forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det`).
  The signs on the finite covers of the torus are in
  {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Cover` and
  {module -checked}`TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.SkewCover`.

These are the signs that
{name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.OrbitTorus.Weight")}`TauCeti.orbitTorusTwistSign`
prescribes from the return map on the two characters trivial on $`S^1`, here obtained as determinant
signs of the model operators.

## Main results

* {forward}`TauCeti.isDetLineCoherentOn_detLineProdMapLoopOperatorEquiv_symm`: the transported
  normalized generators are coherent along families.
* {forward}`TauCeti.detLineOrientationTransport_rayOfNeZero_prodMap_loopOperator`: transport of the
  complex orientation from a complex-linear loop follows the return maps.
* {forward}`TauCeti.sign_detLineEquivOfBijective_prodMap_loopOperator_eq_sign_det`: an operator
  $`(J_0 L_S) \oplus B` has determinant sign $`\operatorname{sgn} \det (1 - P)`.
* {forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det`: the untwisted
  operator has determinant sign $`\operatorname{sgn} \det (1 - P)`.
* {forward}`TauCeti.sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det`:
  the operator twisted along the orbit only has determinant sign $`\operatorname{sgn} \det (1 + P)`.

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_,
  J. Differential Geom. 44 (1996), 818--893 (the determinant signs of the twisted normal operators
  of tori).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (orientations of determinant lines by
  transport from complex-linear operators).
-/

public section

noncomputable section

open Complex
open LinearMap (ker range)
open Set (uIcc left_mem_uIcc right_mem_uIcc)
open scoped Real lp

namespace TauCeti

open CircleSobolev

/-- The `L²` space of mode sequences, the target of `TauCeti.torusModeOperator`. -/
local notation "𝕐[" F "]" => ℓ²(ℕ, WithLp 2 (CircleSobolev 0 F × CircleSobolev 0 F))

variable (T : ℝ) [hT : Fact (0 < T)] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [FiniteDimensional ℂ F] {ℓ : ℝ}

/-! ### Kernel charts of the asymptotic operator beside an invertible operator -/

section Chart

variable {E E' Λ G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G]

/-- The stabilizer $`l \mapsto (J_0 D_2 l, 0)` of $`(J_0 L_S) \oplus B` built from a stabilizer
{lean}`D₂` of $`L_S`. -/
private def torusStab (D₂ : Λ →L[ℝ] CircleSobolev 0 F) : Λ →L[ℝ] CircleSobolev 0 F × E' :=
  ContinuousLinearMap.inl ℝ _ _ ∘L (I • D₂)

/-- The kernel coordinate $`((a, y), l) \mapsto q (a, l)` of the stabilized $`(J_0 L_S) \oplus B`
built from a kernel coordinate {lean}`q` of the stabilized $`L_S`. -/
private def torusCoord (q : CircleSobolev 1 F × Λ →L[ℝ] G) : (CircleSobolev 1 F × E) × Λ →L[ℝ] G :=
  q ∘L (ContinuousLinearMap.fst ℝ _ _).prodMap (ContinuousLinearMap.id ℝ Λ)

/-- *Kernel charts of $`L_S` give kernel charts of $`(J_0 L_S) \oplus B`.* For an invertible
{lean}`B`, if $`(D_2, q)` is a kernel chart of $`L_S`, then
$`(l \mapsto (J_0 D_2 l, 0), ((a, y), l) \mapsto q (a, l))` is a kernel chart of
$`(J_0 L_S) \oplus B`, and it reads the transport of an element {lean}`y` of the determinant line of
$`L_S` along the isomorphisms of kernels and cokernels ({name}`TauCeti.kerProdMapLoopOperatorEquiv`,
{name}`TauCeti.quotientRangeProdMapLoopOperatorEquiv`) as the first chart reads {lean}`y`. -/
private theorem exists_detLineChartEquiv_detLineCongrKerCoker_symm
    (S : C(AddCircle T, F →L[ℝ] F)) {B : E →L[ℝ] E'} (hB : B.IsInvertible)
    {D₂ : Λ →L[ℝ] CircleSobolev 0 F} {q : CircleSobolev 1 F × Λ →L[ℝ] G}
    (h : (((loopOperator T S).coprod D₂).prod q).IsInvertible)
    (y : (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F).detLine) :
    ∃ h' : ((((I • loopOperator T S).prodMap B).coprod (torusStab D₂)).prod
        (torusCoord q)).IsInvertible,
      ContinuousLinearMap.detLineChartEquiv ((I • loopOperator T S).prodMap B) (torusStab D₂)
          (torusCoord q) h'
          ((LinearMap.detLineCongrKerCoker (kerProdMapLoopOperatorEquiv T S hB)
            (quotientRangeProdMapLoopOperatorEquiv T S hB)).symm y) =
        ContinuousLinearMap.detLineChartEquiv (loopOperator T S) D₂ q h y := by
  set Φ : (CircleSobolev 1 F × E) × Λ →ₗ[ℝ] CircleSobolev 1 F × Λ :=
    (LinearMap.fst ℝ _ _).prodMap LinearMap.id
  have hΦ : ∀ y, ((I • loopOperator T S).prodMap B).coprod (torusStab D₂) y = 0 →
      (loopOperator T S).coprod D₂ (Φ y) = 0 := by
    rintro ⟨⟨a, b⟩, l⟩ hy
    have h1 := congrArg Prod.fst hy
    simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coe_prodMap', Prod.map_fst,
      torusStab, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, Prod.fst_add,
      smul_apply, Prod.fst_zero, ← smul_add, smul_eq_zero, I_ne_zero, false_or] at h1
    simpa [Φ] using h1
  have hK : ∀ u : ker ((I • loopOperator T S).prodMap B).toLinearMap,
      Φ ((u : CircleSobolev 1 F × E), 0) =
        ((kerProdMapLoopOperatorEquiv T S hB u : CircleSobolev 1 F), 0) := fun u ↦
    Prod.ext (coe_kerProdMapLoopOperatorEquiv_apply T S hB u).symm rfl
  have hΛ : ∀ y, ((I • loopOperator T S).prodMap B).coprod (torusStab D₂) y = 0 →
      (Φ y).2 = LinearEquiv.refl ℝ Λ y.2 := fun _ _ ↦ rfl
  have hC : ∀ l, quotientRangeProdMapLoopOperatorEquiv T S hB
      (((I • loopOperator T S).prodMap B).toLinearMap.range.mkQ (torusStab D₂ l)) =
        (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F).range.mkQ
          (D₂ (LinearEquiv.refl ℝ Λ l)) := fun l ↦ by
    rw [Submodule.mkQ_apply, quotientRangeProdMapLoopOperatorEquiv_mk]
    simp [torusStab, smul_smul]
  have hq : ∀ y, ((I • loopOperator T S).prodMap B).coprod (torusStab D₂) y = 0 →
      q (Φ y) = LinearEquiv.refl ℝ G (torusCoord q y) := fun _ _ ↦ rfl
  have h' := ContinuousLinearMap.isInvertible_prod_coprod_of_kerCokerEquiv hΦ hK hΛ hC
    (LinearEquiv.refl ℝ G) hq h
  refine ⟨h', ?_⟩
  have := ContinuousLinearMap.detLineChartEquiv_detLineCongrKerCoker hΦ hK hΛ hC
    (LinearEquiv.refl ℝ G) hq h' h
    ((LinearMap.detLineCongrKerCoker (kerProdMapLoopOperatorEquiv T S hB)
      (quotientRangeProdMapLoopOperatorEquiv T S hB)).symm y)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [this]
  simp [LinearEquiv.detLineCongr_refl]

end Chart

/-! ### Coherence along families -/

section Coherence

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']

/-- *The determinant lines of a family of asymptotic operators beside invertible operators and of
its return maps are coherently identified.* Let {lean}`M` be a family of continuous loops and
{lean}`B` a family of invertible operators, both continuous on a parameter set {lean}`s`, and let
{lean}`w x` be the normalized generator of the determinant line of $`1 - \Psi_x(T)`
({name}`LinearMap.detLineEndGenerator`), $`\Psi_x` the propagator of $`\zeta' = M x \zeta`,
transported to the determinant line of $`(J_0 L_{M x}) \oplus B x` along
{name}`TauCeti.detLineProdMapLoopOperatorEquiv`. Then {lean}`w` is coherent on {lean}`s`
({name}`TauCeti.IsDetLineCoherentOn`): a continuous orientation of the determinant line bundle of
the family, although kernels and cokernels jump. A kernel chart of the loop operators $`L_{M x}`
gives a kernel chart of the operators $`(J_0 L_{M x}) \oplus B x` reading {lean}`w x` as it reads
the coherent family of
{name}`TauCeti.CircleSobolev.isDetLineCoherentOn_detLineLoopOperatorEquiv_symm`. -/
theorem isDetLineCoherentOn_detLineProdMapLoopOperatorEquiv_symm {X : Type*}
    [TopologicalSpace X] {M : X → C(AddCircle T, F →L[ℝ] F)} {B : X → E →L[ℝ] E'} {s : Set X}
    (hM : ContinuousOn M s) (hB : ContinuousOn B s) (hBs : ∀ x ∈ s, (B x).IsInvertible)
    {w : ∀ x, ((I • loopOperator T (M x)).prodMap (B x) :
      CircleSobolev 1 F × E →ₗ[ℝ] CircleSobolev 0 F × E').detLine}
    (hw : ∀ x (hx : x ∈ s), w x = (detLineProdMapLoopOperatorEquiv T (M x) (hBs x hx)).symm
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M x t) T) : F →ₗ[ℝ] F)).detLineEndGenerator) :
    IsDetLineCoherentOn (fun x ↦ (I • loopOperator T (M x)).prodMap (B x)) w s := by
  -- On `s`, `w` is the transport of the coherent family of the loop operators.
  have hw' (x : X) (hx : x ∈ s) : w x =
      (LinearMap.detLineCongrKerCoker (kerProdMapLoopOperatorEquiv T (M x) (hBs x hx))
        (quotientRangeProdMapLoopOperatorEquiv T (M x) (hBs x hx))).symm
        ((detLineLoopOperatorEquiv T (M x)).symm
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M x t) T) : F →ₗ[ℝ] F)).detLineEndGenerator) := by
    rw [hw x hx, detLineProdMapLoopOperatorEquiv_eq_trans, LinearEquiv.symm_trans_apply]
  refine isDetLineCoherentOn_iff.2 fun x₀ hx₀ ↦ ?_
  obtain ⟨-, S, _, G, _, q, h₀, hev⟩ := isDetLineCoherentWithinAt_iff.1
    (isDetLineCoherentOn_iff.1 (isDetLineCoherentOn_detLineLoopOperatorEquiv_symm T M s hM) x₀ hx₀)
  obtain ⟨h₀', -⟩ := exists_detLineChartEquiv_detLineCongrKerCoker_symm T (M x₀) (hBs x₀ hx₀) h₀
    ((detLineLoopOperatorEquiv T (M x₀)).symm
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M x₀ t) T) : F →ₗ[ℝ] F)).detLineEndGenerator)
  have hne : w x₀ ≠ 0 := by
    rw [hw' x₀ hx₀]
    exact (LinearEquiv.map_ne_zero_iff _).2 ((LinearEquiv.map_ne_zero_iff _).2
      (LinearMap.detLineEndGenerator_ne_zero _))
  refine isDetLineCoherentWithinAt_of_eventually_sameRay (s := s) (x₀ := x₀)
    (T := fun x ↦ (I • loopOperator T (M x)).prodMap (B x)) (v := w)
    (continuousOn_prodMap_loopOperator T hM hB x₀ hx₀)
    (isFredholm_prodMap_loopOperator T (M x₀) (hBs x₀ hx₀)) hne h₀'
    ((hev.and (self_mem_nhdsWithin (s := s) (a := x₀))).mono fun x hx ↦ ?_)
  obtain ⟨⟨h, hx⟩, hxs⟩ := hx
  obtain ⟨h', -⟩ := exists_detLineChartEquiv_detLineCongrKerCoker_symm T (M x) (hBs x hxs) h
    ((detLineLoopOperatorEquiv T (M x)).symm
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M x t) T) : F →ₗ[ℝ] F)).detLineEndGenerator)
  refine ⟨h', ?_⟩
  -- The readings of `w x` and `w x₀` are those of the coherent family of the loop operators.
  have e : ∀ y ∈ s, ∀ (h₁ : _) (h₂ : _), ContinuousLinearMap.detLineChartEquiv
      ((I • loopOperator T (M y)).prodMap (B y)) (torusStab S.subtypeL) (torusCoord q) h₁ (w y) =
      ContinuousLinearMap.detLineChartEquiv (loopOperator T (M y)) S.subtypeL q h₂
        ((detLineLoopOperatorEquiv T (M y)).symm
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M y t) T) : F →ₗ[ℝ] F)).detLineEndGenerator) := by
    intro y hy h₁ h₂
    rw [hw' y hy]
    exact (exists_detLineChartEquiv_detLineCongrKerCoker_symm T (M y) (hBs y hy) h₂
      _).choose_spec
  exact (congrArg₂ (SameRay ℝ) (e x hxs h' h) (e x₀ hx₀ h₀' h₀)).mpr hx

/-- *Orientation transport along asymptotic operators beside invertible operators follows the return
maps.* Along a path {lean}`M` of loops and a path {lean}`B` of invertible operators, both continuous
on $`[a, b]`, transport of orientations of the determinant lines of the operators
$`(J_0 L_{M \tau}) \oplus B \tau` carries the orientation of the transported normalized generator of
$`1 - \Psi_a(T)` to that of $`1 - \Psi_b(T)`. -/
theorem detLineOrientationTransport_rayOfNeZero_detLineProdMapLoopOperatorEquiv_symm
    {M : ℝ → C(AddCircle T, F →L[ℝ] F)} {B : ℝ → E →L[ℝ] E'} {a b : ℝ}
    (hM : ContinuousOn M (uIcc a b)) (hB : ContinuousOn B (uIcc a b))
    (hBs : ∀ τ ∈ uIcc a b, (B τ).IsInvertible) :
    detLineOrientationTransport (T := fun τ ↦ (I • loopOperator T (M τ)).prodMap (B τ)) a b
        (continuousOn_prodMap_loopOperator T hM hB)
        (fun τ hτ ↦ isFredholm_prodMap_loopOperator T (M τ) (hBs τ hτ))
        (rayOfNeZero ℝ _ ((LinearEquiv.map_ne_zero_iff _).2 (LinearMap.detLineEndGenerator_ne_zero
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M a t) T) : F →ₗ[ℝ] F))) :
          (detLineProdMapLoopOperatorEquiv T (M a) (hBs a left_mem_uIcc)).symm _ ≠ 0)) =
      rayOfNeZero ℝ _ ((LinearEquiv.map_ne_zero_iff _).2 (LinearMap.detLineEndGenerator_ne_zero
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M b t) T) : F →ₗ[ℝ] F))) :
          (detLineProdMapLoopOperatorEquiv T (M b) (hBs b right_mem_uIcc)).symm _ ≠ 0) := by
  classical
  -- The transported generators, extended by zero off `[a, b]`, form a coherent family.
  let W (τ : ℝ) : ((I • loopOperator T (M τ)).prodMap (B τ) :
      CircleSobolev 1 F × E →ₗ[ℝ] CircleSobolev 0 F × E').detLine :=
    if hτ : τ ∈ uIcc a b then (detLineProdMapLoopOperatorEquiv T (M τ) (hBs τ hτ)).symm
      (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M τ t) T) : F →ₗ[ℝ] F)).detLineEndGenerator
    else 0
  have hW := isDetLineCoherentOn_detLineProdMapLoopOperatorEquiv_symm T hM hB hBs (w := W)
    fun τ hτ ↦ dite_eq_left hτ
  have hWa : W a = _ := dite_eq_left left_mem_uIcc
  have hWb : W b = _ := dite_eq_left right_mem_uIcc
  refine (congrArg (detLineOrientationTransport a b _ _) ((ray_eq_iff _ _).2 ?_)).trans
    ((detLineOrientationTransport_rayOfNeZero _ _ hW).trans ((ray_eq_iff _ _).2 ?_))
  · rw [hWa]
  · rw [hWb]

end Coherence

/-! ### The complex orientation -/

section Complex

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Module ℂ E]
  [IsScalarTower ℝ ℂ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [Module ℂ E'] [IsScalarTower ℝ ℂ E']

omit [CompleteSpace E] [CompleteSpace E'] in
/-- *The complex orientation of a complex-linear asymptotic operator beside an invertible operator.*
Let {lean}`S` be a loop of complex-linear maps and {lean}`B` an invertible operator, so that
$`(J_0 L_S) \oplus B` is the real map underlying a complex-linear map {lean}`f`. Then
{name}`TauCeti.detLineProdMapLoopOperatorEquiv` respects complex orientations: the normalized
generator of the determinant line of the complex-linear endomorphism $`1 - \Psi(T)` is carried to a
complex positive element of the determinant line of {lean}`f`. The kernel inclusion
$`a \mapsto (a, 0)` and the cokernel map $`[w] \mapsto [(J_0 w, 0)]` commute with {name}`I`, and so
does the identification for $`L_S`,
{name}`TauCeti.CircleSobolev.isComplexPositiveDetLine_detLineCongrOfEq_detLineLoopOperatorEquiv_symm`.
-/
theorem isComplexPositiveDetLine_detLineCongrOfEq_detLineProdMapLoopOperatorEquiv_symm
    {S : C(AddCircle T, F →L[ℝ] F)} (hSI : ∀ t v, S t (I • v) = I • S t v) {B : E →L[ℝ] E'}
    (hB : B.IsInvertible) {f : CircleSobolev 1 F × E →ₗ[ℂ] CircleSobolev 0 F × E'}
    (hf : f.restrictScalars ℝ = (I • loopOperator T S).prodMap B) :
    f.IsComplexPositiveDetLine (LinearMap.detLineCongrOfEq hf.symm
      ((detLineProdMapLoopOperatorEquiv T S hB).symm
        (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ S t) T) : F →ₗ[ℝ] F)).detLineEndGenerator)) := by
  set A : CircleSobolev 1 F →ₗ[ℂ] CircleSobolev 0 F := (complexLoopOperator T hSI :
    CircleSobolev 1 F →ₗ[ℂ] CircleSobolev 0 F)
  have hA : (loopOperator T S : CircleSobolev 1 F →ₗ[ℝ] CircleSobolev 0 F) =
      A.restrictScalars ℝ := by
    rw [← restrictScalars_complexLoopOperator T hSI, ContinuousLinearMap.coe_restrictScalars]
  rw [detLineProdMapLoopOperatorEquiv_eq_trans, LinearEquiv.symm_trans_apply,
    LinearMap.detLineCongrKerCoker_symm]
  refine (isComplexPositiveDetLine_detLineCongrOfEq_detLineLoopOperatorEquiv_symm hSI
    hA).detLineCongrOfEq_detLineCongrKerCoker hA hf.symm (fun x y h ↦ ?_) fun y y' h ↦ ?_
  · rw [kerProdMapLoopOperatorEquiv_symm_apply, kerProdMapLoopOperatorEquiv_symm_apply, h]
    simp
  · -- The range of the complex-linear `L_S` is stable under `I`.
    rw [LinearEquiv.symm_apply_eq, quotientRangeProdMapLoopOperatorEquiv_mk,
      Submodule.Quotient.eq] at h ⊢
    obtain ⟨u, hu⟩ := h
    refine ⟨I • u, ?_⟩
    simp only [ContinuousLinearMap.coe_coe] at hu ⊢
    rw [loopOperator_I_smul T hSI, hu, Prod.smul_fst, smul_sub, smul_comm I (-I)]

variable {M : ℝ → C(AddCircle T, F →L[ℝ] F)} {B : ℝ → E →L[ℝ] E'} {a b : ℝ}

/-- *Transport of the complex orientation along asymptotic operators beside invertible operators.*
Let {lean}`M` be a path of loops and {lean}`B` a path of invertible operators, both continuous on
$`[a, b]`, such that $`(J_0 L_{M a}) \oplus B a` is the real map underlying a complex-linear map
{lean}`f`, the loop {lean}`M a` consisting of complex-linear maps. Transporting the complex
orientation at {lean}`a`, that of any complex positive element {lean}`z` of the determinant line of
{lean}`f`, along the operators $`(J_0 L_{M \tau}) \oplus B \tau` gives the orientation of the
normalized generator of the determinant line of $`1 - \Psi_b(T)` transported along
{name}`TauCeti.detLineProdMapLoopOperatorEquiv`. -/
theorem detLineOrientationTransport_rayOfNeZero_prodMap_loopOperator
    (hM : ContinuousOn M (uIcc a b)) (hB : ContinuousOn B (uIcc a b))
    (hBs : ∀ τ ∈ uIcc a b, (B τ).IsInvertible) (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    {f : CircleSobolev 1 F × E →ₗ[ℂ] CircleSobolev 0 F × E'}
    (hf : f.restrictScalars ℝ = (I • loopOperator T (M a)).prodMap (B a))
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z) :
    detLineOrientationTransport (T := fun τ ↦ (I • loopOperator T (M τ)).prodMap (B τ)) a b
        (continuousOn_prodMap_loopOperator T hM hB)
        (fun τ hτ ↦ isFredholm_prodMap_loopOperator T (M τ) (hBs τ hτ))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf
            (isFredholm_prodMap_loopOperator T (M a) (hBs a left_mem_uIcc)))) =
      rayOfNeZero ℝ _ ((LinearEquiv.map_ne_zero_iff _).2 (LinearMap.detLineEndGenerator_ne_zero
          (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M b t) T) : F →ₗ[ℝ] F))) :
          (detLineProdMapLoopOperatorEquiv T (M b) (hBs b right_mem_uIcc)).symm _ ≠ 0) := by
  have := (isFredholm_prodMap_loopOperator T (M a)
    (hBs a left_mem_uIcc)).finiteDimensional_quotient_range_of_restrictScalars_eq hf
  -- `z` is a positive multiple of the transported normalized generator, which is complex positive.
  obtain ⟨c, hc, rfl⟩ :=
    (isComplexPositiveDetLine_detLineCongrOfEq_detLineProdMapLoopOperatorEquiv_symm T hMa
      (hBs a left_mem_uIcc) hf).exists_pos_smul_eq hz
  rw [← detLineOrientationTransport_rayOfNeZero_detLineProdMapLoopOperatorEquiv_symm T hM hB hBs]
  congr 1
  refine (ray_eq_iff _ _).2 ?_
  rw [LinearEquiv.map_smul, ← LinearMap.detLineCongrOfEq_symm hf, LinearEquiv.apply_symm_apply]
  exact SameRay.sameRay_pos_smul_left _ hc

/-- *The asymptotic operator beside an invertible operator has determinant sign
$`\operatorname{sgn} \det (1 - P)`.* Let $`D \tau = (J_0 L_{M \tau}) \oplus B \tau` for a path
{lean}`M` of loops and a path {lean}`B` of invertible operators, both continuous on $`[a, b]`, such
that {lean}`D a` is the real map underlying a complex-linear map {lean}`f`, the loop {lean}`M a`
consisting of complex-linear maps. If {lean}`D b` is bijective, equivalently
$`\det (1 - \Psi_b(T)) \ne 0`, every element {lean}`x` of its determinant line in the orientation
transported from the complex orientation of {lean}`D a` reads, in the trivialization given by
bijectivity ({name}`LinearMap.detLineEquivOfBijective`), with the sign of $`\det (1 - \Psi_b(T))`.
The family {lean}`D` is any family equal to these operators, so that the statement applies to
operators such as {name}`TauCeti.periodicTorusOperator` defined in this form; the continuity and
Fredholm proofs it is transported with are arbitrary. -/
theorem sign_detLineEquivOfBijective_prodMap_loopOperator_eq_sign_det
    {D : ℝ → CircleSobolev 1 F × E →L[ℝ] CircleSobolev 0 F × E'}
    (hD : ∀ τ, D τ = (I • loopOperator T (M τ)).prodMap (B τ))
    (hM : ContinuousOn M (uIcc a b)) (hB : ContinuousOn B (uIcc a b))
    (hBs : ∀ τ ∈ uIcc a b, (B τ).IsInvertible) (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    (hDc : ContinuousOn D (uIcc a b)) (hDf : ∀ τ ∈ uIcc a b, (D τ).IsFredholm)
    {f : CircleSobolev 1 F × E →ₗ[ℂ] CircleSobolev 0 F × E'} (hf : f.restrictScalars ℝ = D a)
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    (hb : Function.Bijective (D b)) {x : (D b : CircleSobolev 1 F × E →ₗ[ℝ]
      CircleSobolev 0 F × E').detLine} (hx : x ≠ 0)
    (hxz : rayOfNeZero ℝ x hx = detLineOrientationTransport (T := D) a b hDc hDf
      (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
        (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf (hDf a left_mem_uIcc)))) :
    SignType.sign ((D b : CircleSobolev 1 F × E →ₗ[ℝ]
        CircleSobolev 0 F × E').detLineEquivOfBijective hb x) =
      SignType.sign
        (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M b t) T) : F →ₗ[ℝ] F))) := by
  obtain rfl : D = fun τ ↦ (I • loopOperator T (M τ)).prodMap (B τ) := funext hD
  rw [detLineOrientationTransport_rayOfNeZero_prodMap_loopOperator T hM hB hBs hMa hf hz,
    ray_eq_iff, detLineProdMapLoopOperatorEquiv_def] at hxz
  exact LinearMap.sign_detLineEquivOfBijective_eq_sign_det_of_sameRay _ hb _ _ hx hxz

end Complex

/-! ### The absolute determinant signs of the periodic orbit-torus operators -/

section Periodic

variable {M : ℝ → C(AddCircle T, F →L[ℝ] F)} {a b : ℝ}

/-- *The untwisted orbit-torus operator has determinant sign $`\operatorname{sgn} \det (1 - P)`.*
Let {lean}`M` be a path of infinitesimally symplectic loops, continuous on $`[a, b]`, whose loop
{lean}`M a` consists of complex-linear maps, so that the operator
$`\partial s + J_0 (\partial t - M a)` on maps periodic in $`s` is the real map underlying a
complex-linear map {lean}`f`. Let the operator $`\partial s + J_0 (\partial t - M b)` on maps
periodic in $`s` be bijective, equivalently $`\det (1 - \Psi_b(T)) \ne 0`. Every element {lean}`x`
of its determinant line in the orientation transported from the complex orientation of
$`\partial s + J_0 (\partial t - M a)` reads, in the trivialization given by bijectivity
({name}`LinearMap.detLineEquivOfBijective`), with the sign of $`\det (1 - \Psi_b(T))`. So the
transported complex orientation is the orientation given by bijectivity exactly when
$`\det (1 - \Psi_b(T)) > 0`. -/
theorem sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det (hℓ : ℓ ≠ 0)
    (hM : ContinuousOn M (uIcc a b))
    (hMs : ∀ τ ∈ uIcc a b, ∀ t v w, (inner ℂ (M τ t v) w).im + (inner ℂ v (M τ t w)).im = 0)
    (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    {f : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℂ]
      CircleSobolev 0 F × 𝕐[F]}
    (hf : f.restrictScalars ℝ = periodicTorusOperator T ℓ (M a))
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    (hb : Function.Bijective (periodicTorusOperator T ℓ (M b)))
    {x : (periodicTorusOperator T ℓ (M b) :
      CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
        CircleSobolev 0 F × 𝕐[F]).detLine} (hx : x ≠ 0)
    (hxz : rayOfNeZero ℝ x hx =
      detLineOrientationTransport (T := fun τ ↦ periodicTorusOperator T ℓ (M τ)) a b
        ((continuous_periodicTorusOperator T ℓ).comp_continuousOn hM)
        (fun τ hτ ↦ isFredholm_periodicTorusOperator T hℓ (M τ) (hMs τ hτ))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf
            (isFredholm_periodicTorusOperator T hℓ (M a) (hMs a left_mem_uIcc))))) :
    SignType.sign ((periodicTorusOperator T ℓ (M b) :
        CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
          CircleSobolev 0 F × 𝕐[F]).detLineEquivOfBijective hb x) =
      SignType.sign
        (LinearMap.det (1 - (↑(dysonSeriesLeft (fun t : ℝ ↦ M b t) T) : F →ₗ[ℝ] F))) :=
  sign_detLineEquivOfBijective_prodMap_loopOperator_eq_sign_det T
    (fun τ ↦ periodicTorusOperator_eq_prodMap T ℓ (M τ)) hM
    ((continuous_torusModeOperator T _).comp_continuousOn hM)
    (fun τ hτ ↦ isInvertible_torusModeOperator_periodic T hℓ (M τ) (hMs τ hτ)) hMa
    ((continuous_periodicTorusOperator T ℓ).comp_continuousOn hM)
    (fun τ hτ ↦ isFredholm_periodicTorusOperator T hℓ (M τ) (hMs τ hτ)) hf hz hb hx hxz

/-- *The orbit-torus operator twisted along the orbit has determinant sign
$`\operatorname{sgn} \det (1 + P)`.* Let {lean}`M` be a path of infinitesimally symplectic loops,
continuous on $`[a, b]`, whose loop {lean}`M a` consists of complex-linear maps. On maps periodic in
$`s` and antiperiodic along the orbit, realized in the periodic gauge, the operators are
$`\partial s + J_0 (\partial t - (M \tau)_a)` for the loops $`(M \tau)_a` given by
{lean}`fun τ ↦ TauCeti.CircleSobolev.antiperiodicGaugeLoop T (M τ)`, and the one at {lean}`a` is the
real map underlying a complex-linear map {lean}`f`. If $`\partial s + J_0 (\partial t - (M b)_a)` is
bijective, equivalently $`\det (1 + \Psi_b(T)) \ne 0`, every element {lean}`x` of its determinant
line in the orientation transported from the complex orientation at {lean}`a` reads, in the
trivialization given by bijectivity, with the sign of $`\det (1 + \Psi_b(T))`, where $`\Psi_b(T)` is
the return map of $`\zeta' = M b \zeta`. -/
theorem sign_detLineEquivOfBijective_periodicTorusOperator_antiperiodicGaugeLoop_eq_sign_det
    (hℓ : ℓ ≠ 0)
    (hM : ContinuousOn M (uIcc a b))
    (hMs : ∀ τ ∈ uIcc a b, ∀ t v w, (inner ℂ (M τ t v) w).im + (inner ℂ v (M τ t w)).im = 0)
    (hMa : ∀ t v, M a t (I • v) = I • M a t v)
    {f : CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℂ]
      CircleSobolev 0 F × 𝕐[F]}
    (hf : f.restrictScalars ℝ = periodicTorusOperator T ℓ (antiperiodicGaugeLoop T (M a)))
    {z : (f.restrictScalars ℝ).detLine} (hz : f.IsComplexPositiveDetLine z)
    (hb : Function.Bijective (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T (M b))))
    {x : (periodicTorusOperator T ℓ (antiperiodicGaugeLoop T (M b)) :
      CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
        CircleSobolev 0 F × 𝕐[F]).detLine} (hx : x ≠ 0)
    (hxz : rayOfNeZero ℝ x hx =
      detLineOrientationTransport
        (T := fun τ ↦ periodicTorusOperator T ℓ (antiperiodicGaugeLoop T (M τ))) a b
        ((continuous_periodicTorusOperator T ℓ).comp_continuousOn
          ((continuous_antiperiodicGaugeLoop T).comp_continuousOn hM))
        (fun τ hτ ↦ isFredholm_periodicTorusOperator T hℓ _
          (im_inner_antiperiodicGaugeLoop_add_eq_zero T (hMs τ hτ)))
        (rayOfNeZero ℝ (LinearMap.detLineCongrOfEq hf z)
          (hz.detLineCongrOfEq_ne_zero_of_isFredholm hf
            (isFredholm_periodicTorusOperator T hℓ _
              (im_inner_antiperiodicGaugeLoop_add_eq_zero T (hMs a left_mem_uIcc)))))) :
    SignType.sign ((periodicTorusOperator T ℓ (antiperiodicGaugeLoop T (M b)) :
        CircleSobolev 1 F × torusModeSobolev F (periodicModeFrequency ℓ) →ₗ[ℝ]
          CircleSobolev 0 F × 𝕐[F]).detLineEquivOfBijective hb x) =
      SignType.sign
        (LinearMap.det (1 + (↑(dysonSeriesLeft (fun t : ℝ ↦ M b t) T) : F →ₗ[ℝ] F))) := by
  rw [← one_sub_dysonSeriesLeft_antiperiodicGaugeLoop_period]
  exact sign_detLineEquivOfBijective_periodicTorusOperator_eq_sign_det T
    (M := fun τ ↦ antiperiodicGaugeLoop T (M τ)) hℓ
    ((continuous_antiperiodicGaugeLoop T).comp_continuousOn hM)
    (fun τ hτ ↦ im_inner_antiperiodicGaugeLoop_add_eq_zero T (hMs τ hτ))
    (antiperiodicGaugeLoop_apply_I_smul T hMa) hf hz hb hx hxz

end Periodic

end TauCeti
